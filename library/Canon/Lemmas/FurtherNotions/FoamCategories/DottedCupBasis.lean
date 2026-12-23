/-
The dotted cups as a basis of the foams from the identity web to a closed web.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.StateSpaceRank

/-!
# The basis of dotted cups

With vanishing parameter the foams from the shifted identity webs to a closed web have a basis of
cups with one dot, or none, on each circle.

* `FurtherNotions.Sl2Foam.IsSignedDot`: a dot on an upright of a web, up to sign.
* `FurtherNotions.Sl2Foam.exists_basis_dottedCups`: the basis.
* `FurtherNotions.Sl2Foam.exists_basis_resolve`: for the resolutions of a link diagram.
-/

open CategoryTheory PresentedBicategory FoamCat.Sl2 FurtherTheory FurtherTheory.Sl2Foam
open scoped DirectSum

noncomputable section

namespace FurtherNotions.Sl2Foam

variable {m n : ℕ} {ℓ : Labels m} {w : List (Rung m)}

/-- A dot on an upright labelled `1` of the web `w`, with a sign. -/
def IsSignedDot (ℓ : Labels m) (w : List (Rung m)) (d : Cell m) : Prop :=
  ∃ (a q : List (Rung m)) (ν : Labels m) (j : Fin m) (ε : ℤˣ), w = a ++ q ∧
    wordAct Rung.act q (some ℓ) = some ν ∧ ν j = 1 ∧
      d = (ε : ℤ) • foamCell (some ℓ) a (.dot j) q

/-- A dot is a foam of degree `2` from the web to itself. -/
theorem IsSignedDot.mem {d : Cell m} (h : IsSignedDot ℓ w d) : d ∈ cellsDeg (some ℓ) w w 2 := by
  obtain ⟨a, q, ν, j, ε, rfl, -, -, rfl⟩ := h
  exact Submodule.smul_mem _ _
    ⟨foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod]), dot_mem⟩

section Cube

variable {K : Type*} [Field K] {x : Bool → K} {φ : LadderColourings ℓ w ≃ (Fin n → Bool)}

/-- Every circle has a dot that acts as its variable. -/
theorem exists_signedDot (hx : x false + x true = 0) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (hφ : IsCube ℓ w φ) (i : Fin n) :
    ∃ d, IsSignedDot ℓ w d ∧ IsCircleVar x φ d i := by
  obtain ⟨a, q, ν, j, e, haq, hν, hj, he⟩ := hφ.exists_coord h02 hw i
  refine ⟨_, ⟨a, q, ν, j, if e = true then -1 else 1, haq, hν, hj, ?_⟩,
    isCircleVar_dot hx h02 haq hν hj he⟩
  split_ifs <;> simp

/-- Dots on different circles turn the cup without dots into the cup with these dots. -/
theorem cup_mul_prod {q p : Finset (Fin n) → Cell m} (h : IsDottedCups x φ q p)
    {d : Fin n → Cell m} (hd : ∀ i, IsCircleVar x φ (d i) i) {L : List (Fin n)} (hL : L.Nodup) :
    q ∅ * (L.map d).prod - q L.toFinset ∈ foamIdeal (some ℓ) [] w := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L i ih =>
    obtain ⟨hL, -, hi⟩ := List.nodup_append.1 hL
    have hi' : i ∉ L.toFinset := fun hm => hi i (List.mem_toFinset.1 hm) i (by simp) rfl
    have h1 := mul_mem_ideal_of_mem_cells (ih hL) (hd i).1
    have h2 := h.cup_mul (hd i) L.toFinset
    rw [if_neg hi'] at h2
    have h3 := add_mem h1 h2
    rw [sub_mul, sub_add_sub_cancel] at h3
    rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.union_comm, ← Finset.insert_eq]

end Cube

/-- **The basis of dotted cups.**  For a closed web whose colourings are those of `n` circles there
are a cup and dots on its circles such that, with vanishing parameter, the cups with one dot on each
circle of a set and none on the others form a basis of the foams from the shifted identity webs. -/
theorem exists_basis_dottedCups (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (_ : LadderColourings ℓ w ≃ (Fin n → Bool)) (u : Cell m) (d : Fin n → Cell m)
      (b : Module.Basis (Finset (Fin n)) ℤ (⨁ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
        FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw))),
      (∀ i, IsSignedDot ℓ w (d i)) ∧ ∀ L : List (Fin n), L.Nodup →
        ∃ h : u * (L.map d).prod ∈ cellsDeg (some ℓ) [] w (2 * L.length - n - 0),
          b L.toFinset = DirectSum.of (fun t : ℤ => ((FoamZero.web [] t (wordAct_nil _) :
            FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw))
              (2 * L.length - n : ℤ) (webHom h) := by
  classical
  obtain ⟨n, ψ, hψ⟩ := exists_checkerCube h02 hw
  obtain ⟨q, p, h⟩ := exists_dottedCups Colouring.genericVar_ne Colouring.genericVar_add
    (fun f => Colouring.eq_zero_of_eval₂_genericVar) h02 hw hψ.isCube
  choose d hd hdv using exists_signedDot Colouring.genericVar_add h02 hw hψ.isCube
  choose J hinj hrange hJ using fun t => h.exists_chainHom h02 hw t 0
  let e : (⨁ t : ℤ, ((FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw)) ≃ₗ[ℤ]
        ((Fin n → Bool) → ℤ) :=
    (AddEquiv.ofBijective _ (bijective_toAddMonoid hinj fun t F => by
      rw [hrange, sub_zero])).toIntLinearEquiv
  have hdeg : ∀ L : List (Fin n), (L.map d).prod ∈ cellsDeg (some ℓ) w w (2 * L.length) := by
    intro L
    induction L with
    | nil => exact cellsDeg_of_eq (one_mem_cellsDeg _ _) (by simp)
    | cons i L ih =>
      exact cellsDeg_of_eq (mul_mem_cellsDeg (hd i).mem ih) (by push_cast [List.length_cons]; ring)
  have hmem : ∀ L : List (Fin n),
      q ∅ * (L.map d).prod ∈ cellsDeg (some ℓ) [] w (2 * L.length - n - 0) := fun L =>
    cellsDeg_of_eq (mul_mem_cellsDeg (h.cup_mem ∅) (hdeg L)) (by simp; ring)
  refine ⟨n, ψ, q ∅, d, (Module.Basis.ofEquivFun e).reindex (labelSetEquiv n), hd, fun L hL =>
    ⟨hmem L, e.injective ?_⟩⟩
  have hval : e (DirectSum.of _ (2 * L.length - n : ℤ) (webHom (hmem L))) =
      J (2 * L.length - n) (webHom (hmem L)) := DirectSum.toAddMonoid_of J _ _
  rw [hval, Module.Basis.reindex_apply, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  refine h.stateCell_inj h02 ?_
  rw [stateCell_single, Equiv.apply_symm_apply]
  have h1 := sub_mem (hJ _ _ _ (hmem L) rfl) (foamIdeal_le_zeroIdeal (cup_mul_prod h hdv hL))
  rwa [sub_sub_sub_cancel_left] at h1

section Quotient

variable {x y : Option (Labels m)} {u v : List (Rung m)} {t t' : ℤ}
  {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y} {c : Cell m}

/-- The quotient by the parameter sends the foam of a combination to its class. -/
theorem toZero_map₂_cellOf (hc : c ∈ foamCells x u v) :
    (FoamDiagrams.toZero m).map₂ (FreeFoam.cellOf (hu := hu) (hv := hv) hc) =
      webCell (hu := hu) (hv := hv) hc := by
  exact (substFunctor_map₂_cell (Gen.toCell m) (Gen.toCell_mem_cells m)
    (toCell_subst_mem_ideal m) (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y)
      (homMk v hv) hc).trans (cell_congr (subst_ι_self c))

/-- The same between shifted webs. -/
theorem toZero_map₂_homOf (hc : c ∈ cellsDeg x u v (t - t')) :
    (Foam.toZero m).map₂ (FreeFoam.homOf (hu := hu) (hv := hv) hc) =
      webHom (hu := hu) (hv := hv) hc := by
  refine funext fun _ => funext fun _ => Subtype.ext ?_
  exact toZero_map₂_cellOf hc.1

end Quotient

/-- Foams of equal combinations and shifts agree in the sum over all shifts. -/
theorem of_webHom_congr {hw : wordAct Rung.act w (some ℓ) = some ℓ} {t t' : ℤ} {c c' : Cell m}
    (hc : c ∈ cellsDeg (some ℓ) [] w (t - 0)) (hc' : c' ∈ cellsDeg (some ℓ) [] w (t' - 0))
    (ht : t = t') (h : c = c') :
    DirectSum.of (fun t : ℤ => ((FoamZero.web [] t (wordAct_nil _) :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web w 0 hw)) t (webHom hc) =
        DirectSum.of _ t' (webHom hc') := by
  subst ht h
  rfl

/-- **The basis of dotted cups of a smoothing.**  Each smoothing of the crossings of a link diagram
gives a closed web, with a cup and a dot on each of its circles such that the cups with one dot on
each circle of a set and none on the others become a basis of the foams from the shifted identity
webs when the parameter is set equal to zero. -/
theorem exists_basis_resolve (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    {B : List (Block m)} (hB : Resolves ℓ w B) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (s : (linkDiagram ℓ w).State) :
    let v := resolve B (FoamCat.stateBit s)
    let hv : wordAct Rung.act v (some ℓ) = some ℓ := (hB.wordAct_resolve _).trans hw
    ∃ (u : Cell m) (d : (linkDiagram ℓ w).Circle s → Cell m)
      (b : Module.Basis (Finset ((linkDiagram ℓ w).Circle s)) ℤ (⨁ t : ℤ,
        ((Foam.toZero m).map (Foam.web [] t (wordAct_nil (some ℓ))) ⟶
          (Foam.toZero m).map (Foam.web v 0 hv)))),
      (∀ c, IsSignedDot ℓ v (d c)) ∧ ∀ L : List ((linkDiagram ℓ w).Circle s), L.Nodup →
        ∃ h : u * (L.map d).prod ∈ cellsDeg (some ℓ) [] v
            (2 * L.length - Fintype.card ((linkDiagram ℓ w).Circle s) - 0),
          b L.toFinset = DirectSum.of (fun t : ℤ =>
            ((Foam.toZero m).map (Foam.web [] t (wordAct_nil (some ℓ))) ⟶
              (Foam.toZero m).map (Foam.web v 0 hv)))
                (2 * L.length - Fintype.card ((linkDiagram ℓ w).Circle s))
                  ((Foam.toZero m).map₂ (FreeFoam.homOf h)) := by
  classical
  intro v hv
  obtain ⟨n, ψ, u, d, b, hd, hb⟩ := exists_basis_dottedCups h02 hv
  obtain ⟨σ⟩ := hB.nonempty_circle_equiv h02 hw s ψ
  obtain rfl : Fintype.card ((linkDiagram ℓ w).Circle s) = n := by
    rw [Fintype.card_congr σ, Fintype.card_fin]
  let b' := b.reindex (Equiv.finsetCongr σ).symm
  have hb' : ∀ L : List ((linkDiagram ℓ w).Circle s), b' L.toFinset = b (L.map σ).toFinset :=
    fun L => (Module.Basis.reindex_apply _ _ _).trans <| congrArg b <| by
      ext i
      simp [← σ.eq_symm_apply]
  refine ⟨u, fun c => d (σ c), b', fun c => hd _, fun L hL => ?_⟩
  obtain ⟨h, e⟩ := hb (L.map σ) (hL.map σ.injective)
  have hlen : (L.map σ).length = L.length := List.length_map _
  have hprod : ((L.map σ).map d).prod = (L.map fun c => d (σ c)).prod := by
    rw [List.map_map, Function.comp_def]
  refine ⟨hlen ▸ hprod ▸ h, ?_⟩
  rw [toZero_map₂_homOf]
  exact (hb' L).trans (e.trans (of_webHom_congr h _ (by rw [hlen]) (by rw [hprod])))

end FurtherNotions.Sl2Foam
