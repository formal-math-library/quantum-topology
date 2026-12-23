/-
The homology of the factorizations of webs as a functor on foams.
-/
import Canon.Lemmas.FoamCategories.Comparison.GradedHomology
import Canon.Lemmas.FoamCategories.Comparison.RetractBimodules
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.ZeroExtension

/-!
# The homology of factorizations as a functor on webs and foams

Between two sequences of labels with `M` pigments a web goes to the homology modulo an ideal of
the factorization of its word for `sl_N`, and a class of foams to the map of any of its
combinations.  The pieces of a parity and of the degrees `j - t` make a functor on the shifted
webs `f{t}`; a web that leaves the labels goes to zero.

* `FoamCat.foamHomologyMap`: the map of a class of foams.
* `FoamCat.foamHomologyMap_foam`: every combination of the class gives it.
* `FoamCat.homologyPieceFunctor`: the functor of a parity and a degree; its values are given by
  `FoamCat.homologyPieceEquiv` and `FoamCat.homologyPieceEquiv_map`.
* `FoamCat.homologyPieceFunctor_isZero`: a label above `N` gives zero.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Bicategory MvPolynomial PresentedBicategory SymModel
  FoamTwoCategory

variable {k : Type} [Field k] [CharZero k] {M : ℕ} {a b : NFoamDiagrams k M} {l l' : List ℕ}
  (ha : eraseObject (label a) = some l) (hb : eraseObject (label b) = some l') (N : ℕ)
  (J : Ideal (MvPolynomial (Σ e, Fin (endColour l l' e)) k))
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
  (hl : l.sum ≤ M)

/-- The homology of the factorization of a word is a vector space over the field. -/
instance instModuleWordHomology {w : List WebStep}
    {h : wordAct (webAct M) w (some l) = some l'} :
    Module k ((wordStabilisation h k N).homology J) :=
  MarkedWeb.instModuleHomology

variable {f g h : a ⟶ b} (hf : wordAct (webAct M) (word f) (some l) = some l')
  (hg : wordAct (webAct M) (word g) (some l) = some l')
  (hh : wordAct (webAct M) (word h) (some l) = some l')

omit [CharZero k] in
include ha hb in
/-- A web that does not lead from the one sequence to the other is zero. -/
theorem isZero_of_not_leads (h : ¬wordAct (webAct M) (word f) (some l) = some l') :
    Limits.IsZero f :=
  isZero_of_wordAct ((wordAct_word f).resolve_left fun e => h (by rwa [ha, hb] at e))

omit [CharZero k] in
include ha in
/-- Combinations between two webs are combinations between their words. -/
theorem mem_cells_of_mem_cellsBetween {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) :
    ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) (word f) (word g) :=
  ha ▸ hρ

/-- The homology of the factorization of a web. -/
abbrev webHomology : Type :=
  (wordStabilisation hf k N).homology J

/-- The map of homology of a combination of foams. -/
abbrev cellHomologyMap {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) :
    webHomology N J hf →ₗ[MvPolynomial (Σ e, Fin (endColour l l' e)) k] webHomology N J hg :=
  Koszul.Stabilisation.homologyMap J (foamQuotMap hf hg hx hl N ρ
    (mem_cells_of_mem_cellsBetween ha hρ))

/-- The map of homology of a class of foams. -/
def foamHomologyMap (η : f ⟶ g) :
    webHomology N J hf →ₗ[MvPolynomial (Σ e, Fin (endColour l l' e)) k] webHomology N J hg :=
  cellHomologyMap ha N J hx hl hf hg (exists_foam η).choose_spec.1

/-- **Every combination of the class gives its map.** -/
theorem foamHomologyMap_foam {ρ : FoamCell k} (hρ : ρ ∈ cellsBetween f g) :
    foamHomologyMap ha N J hx hl hf hg (foam f g ρ) = cellHomologyMap ha N J hx hl hf hg hρ := by
  refine congrArg (Koszul.Stabilisation.homologyMap J) (foamQuotMap_congr _ _ ?_)
  have e := (foam_eq_foam_iff hρ (exists_foam (foam f g ρ)).choose_spec.1).1
    (exists_foam (foam f g ρ)).choose_spec.2
  rw [ha] at e
  exact FoamEq.symm e

/-- The identity gives the identity. -/
theorem foamHomologyMap_id : foamHomologyMap ha N J hx hl hf hf (𝟙 f) = LinearMap.id := by
  rw [← foam_one, foamHomologyMap_foam ha N J hx hl hf hf (one_mem_cells _ _), cellHomologyMap,
    foamQuotMap_one, Koszul.Stabilisation.homologyMap_id]

/-- Composites give composites. -/
theorem foamHomologyMap_comp (η : f ⟶ g) (θ : g ⟶ h) :
    foamHomologyMap ha N J hx hl hf hh (η ≫ θ) =
      foamHomologyMap ha N J hx hl hg hh θ ∘ₗ foamHomologyMap ha N J hx hl hf hg η := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  obtain ⟨σ, hσ, rfl⟩ := exists_foam θ
  rw [foam_comp hρ hσ, foamHomologyMap_foam ha N J hx hl hf hh (mul_mem_cells hρ hσ),
    foamHomologyMap_foam ha N J hx hl hf hg hρ, foamHomologyMap_foam ha N J hx hl hg hh hσ]
  exact (congrArg (Koszul.Stabilisation.homologyMap J) (foamQuotMap_mul (hx := hx) (hl := hl)
    hf hg hh N (hm := mem_cells_of_mem_cellsBetween ha hρ)
    (hm' := mem_cells_of_mem_cellsBetween ha hσ)
    (mem_cells_of_mem_cellsBetween ha (mul_mem_cells hρ hσ)))).trans
      (Koszul.Stabilisation.homologyMap_comp J _ _)

/-- Sums give sums. -/
theorem foamHomologyMap_add (η θ : f ⟶ g) :
    foamHomologyMap ha N J hx hl hf hg (η + θ) =
      foamHomologyMap ha N J hx hl hf hg η + foamHomologyMap ha N J hx hl hf hg θ := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  obtain ⟨σ, hσ, rfl⟩ := exists_foam θ
  rw [← foam_add hρ hσ]
  exact ((foamHomologyMap_foam ha N J hx hl hf hg (add_mem hρ hσ)).trans
    ((congrArg (Koszul.Stabilisation.homologyMap J) (foamQuotMap_add (hx := hx) (hl := hl)
      hf hg N (hm := mem_cells_of_mem_cellsBetween ha hρ)
      (hm' := mem_cells_of_mem_cellsBetween ha hσ)
      (mem_cells_of_mem_cellsBetween ha (add_mem hρ hσ)))).trans
        (Koszul.Stabilisation.homologyMap_add J _ _))).trans
    (congrArg₂ (· + ·) (foamHomologyMap_foam ha N J hx hl hf hg hρ).symm
      (foamHomologyMap_foam ha N J hx hl hf hg hσ).symm)

/-- Zero gives zero. -/
theorem foamHomologyMap_zero : foamHomologyMap ha N J hx hl hf hg 0 = 0 := by
  simpa using foamHomologyMap_add ha N J hx hl hf hg 0 0

/-- Multiples give multiples. -/
theorem foamHomologyMap_smul (c : k) (η : f ⟶ g) :
    foamHomologyMap ha N J hx hl hf hg (c • η) =
      (C c : MvPolynomial (Σ e, Fin (endColour l l' e)) k) •
        foamHomologyMap ha N J hx hl hf hg η := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  rw [← foam_smul c hρ]
  exact ((foamHomologyMap_foam ha N J hx hl hf hg (Submodule.smul_mem _ c hρ)).trans
    ((congrArg (Koszul.Stabilisation.homologyMap J) (foamQuotMap_smul (hx := hx) (hl := hl)
      hf hg N c (hm := mem_cells_of_mem_cellsBetween ha hρ)
      (mem_cells_of_mem_cellsBetween ha (Submodule.smul_mem _ c hρ)))).trans
        (Koszul.Stabilisation.homologyMap_smul J _ _))).trans
    (congrArg ((C c : MvPolynomial (Σ e, Fin (endColour l l' e)) k) • ·)
      (foamHomologyMap_foam ha N J hx hl hf hg hρ).symm)

/-- The classes of a parity and a degree. -/
abbrev webPiece (ε : ZMod 2) (j : ℤ) : Submodule k (webHomology N J hf) :=
  (wordWeb hf).homologyPiece N (endPotential k l l' N)
    (isExact_rowRight_wordWeb _) (sum_rowLeft_mul_rowRight_wordWeb _ N) J ε j

/-- A class of degree `d` moves the pieces by `d`. -/
theorem foamHomologyMap_mem_webPiece {η : f ⟶ g} {d : ℤ} (hη : η ∈ Grading.deg f g d)
    {ε : ZMod 2} {j : ℤ} {q : webHomology N J hf} (hq : q ∈ webPiece N J hf ε j) :
    foamHomologyMap ha N J hx hl hf hg η q ∈ webPiece N J hg ε (j + d) := by
  obtain ⟨ρ, hρ, hd, e⟩ := Hom₂.mem_degree_iff.1 hη
  rw [show η = foam f g ρ from e.symm.trans (foam_eq_mk hρ).symm,
    foamHomologyMap_foam ha N J hx hl hf hg hρ]
  exact homologyMap_foamQuotMap_mem_homologyPiece _ _ N hd hq

section Shifted

variable {u v : Shifted.Hom (Shifted.mk a) (Shifted.mk b)}

/-- The map between the pieces of two shifted webs. -/
def homologyPieceMap (ε : ZMod 2) (j : ℤ)
    (hu : wordAct (webAct M) (word u.1) (some l) = some l')
    (hv : wordAct (webAct M) (word v.1) (some l) = some l') (η : u ⟶ v) :
    webPiece N J hu ε (j - u.2) →ₗ[k] webPiece N J hv ε (j - v.2) where
  toFun q := ⟨foamHomologyMap ha N J hx hl hu hv η.1 q,
    Eq.mp (congrArg (fun i => _ ∈ webPiece N J hv ε i) (sub_add_sub_cancel j u.2 v.2))
      (foamHomologyMap_mem_webPiece ha N J hx hl hu hv η.2 q.2)⟩
  map_add' p q := Subtype.ext ((foamHomologyMap ha N J hx hl hu hv η.1).map_add p q)
  map_smul' c q := Subtype.ext ((foamHomologyMap ha N J hx hl hu hv η.1).map_smul (C c) q.1)

end Shifted

/-- The pieces of a parity and degree on the shifted webs that do not leave the labels. -/
def shiftedPieces (ε : ZMod 2) (j : ℤ) :
    ZeroExtension (fun u : Shifted.Hom (Shifted.mk a) (Shifted.mk b) =>
      wordAct (webAct M) (word u.1) (some l) = some l') k where
  isZero h := (Limits.IsZero.iff_id_eq_zero _).2
    (Subtype.ext ((Limits.IsZero.iff_id_eq_zero _).1 (isZero_of_not_leads ha hb h)))
  obj u hu := ModuleCat.of k (webPiece N J hu ε (j - u.2))
  map hu hv η := ModuleCat.ofHom (homologyPieceMap ha N J hx hl ε j hu hv η)
  map_id hu := ModuleCat.hom_ext <| LinearMap.ext fun q => Subtype.ext
    (LinearMap.congr_fun (foamHomologyMap_id ha N J hx hl hu) q.1)
  map_comp hu hv hw η θ := ModuleCat.hom_ext <| LinearMap.ext fun q => Subtype.ext
    (LinearMap.congr_fun (foamHomologyMap_comp ha N J hx hl hu hv hw η.1 θ.1) q.1)
  map_add hu hv η θ := ModuleCat.hom_ext <| LinearMap.ext fun q => Subtype.ext
    (LinearMap.congr_fun (foamHomologyMap_add ha N J hx hl hu hv η.1 θ.1) q.1)

/-- **The pieces of a parity and degree as a functor on shifted webs.** -/
def homologyPieceFunctor (ε : ZMod 2) (j : ℤ) :
    Shifted.Hom (Shifted.mk a) (Shifted.mk b) ⥤ ModuleCat.{0} k :=
  (shiftedPieces ha hb N J hx hl ε j).functor

instance homologyPieceFunctor_additive (ε : ZMod 2) (j : ℤ) :
    (homologyPieceFunctor ha hb N J hx hl ε j).Additive :=
  inferInstanceAs (shiftedPieces ha hb N J hx hl ε j).functor.Additive

/-- The value at a shifted web that does not leave the labels. -/
def homologyPieceEquiv (ε : ZMod 2) (j : ℤ) {u : Shifted.Hom (Shifted.mk a) (Shifted.mk b)}
    (hu : wordAct (webAct M) (word u.1) (some l) = some l') :
    (homologyPieceFunctor ha hb N J hx hl ε j).obj u ≃ₗ[k] webPiece N J hu ε (j - u.2) :=
  (shiftedPieces ha hb N J hx hl ε j).objEquiv hu

/-- The value at a foam between such webs. -/
theorem homologyPieceEquiv_map (ε : ZMod 2) (j : ℤ)
    {u v : Shifted.Hom (Shifted.mk a) (Shifted.mk b)}
    (hu : wordAct (webAct M) (word u.1) (some l) = some l')
    (hv : wordAct (webAct M) (word v.1) (some l) = some l') (η : u ⟶ v)
    (q : (homologyPieceFunctor ha hb N J hx hl ε j).obj u) :
    (homologyPieceEquiv ha hb N J hx hl ε j hv
        ((homologyPieceFunctor ha hb N J hx hl ε j).map η q)).1 =
      foamHomologyMap ha N J hx hl hu hv η.1 (homologyPieceEquiv ha hb N J hx hl ε j hu q).1 :=
  congrArg Subtype.val ((shiftedPieces ha hb N J hx hl ε j).objEquiv_map hu hv η q)

/-- The functor is linear. -/
theorem homologyPieceFunctor_map_smul (ε : ZMod 2) (j : ℤ)
    {u v : Shifted.Hom (Shifted.mk a) (Shifted.mk b)} (c : k) {η θ : u ⟶ v}
    (e : θ.1 = c • η.1) :
    (homologyPieceFunctor ha hb N J hx hl ε j).map θ =
      c • (homologyPieceFunctor ha hb N J hx hl ε j).map η :=
  (shiftedPieces ha hb N J hx hl ε j).functor_map_eq_smul c fun hu hv =>
    ModuleCat.hom_ext <| LinearMap.ext fun q => Subtype.ext <| by
      show foamHomologyMap ha N J hx hl hu hv θ.1 q.1 = _
      rw [e, foamHomologyMap_smul]
      rfl

include ha in
/-- A web through a label above `N` goes to zero. -/
theorem homologyPieceFunctor_isZero (ε : ZMod 2) (j : ℤ)
    {u : Shifted.Hom (Shifted.mk a) (Shifted.mk b)} (r : Fin ((word u.1).length + 1))
    (p : Fin (regionLabels M (word u.1) l r).length)
    (hp : N < (regionLabels M (word u.1) l r)[p]) :
    Limits.IsZero ((homologyPieceFunctor ha hb N J hx hl ε j).obj u) :=
  (shiftedPieces ha hb N J hx hl ε j).isZero_functor_obj fun hu =>
    have := subsingleton_homology_wordStabilisation hu (K := k) J r p hp
    inferInstanceAs (Subsingleton (webPiece N J hu ε (j - u.2)))

end FoamCat

end
