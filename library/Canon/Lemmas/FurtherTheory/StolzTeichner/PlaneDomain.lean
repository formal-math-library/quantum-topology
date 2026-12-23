import Canon.FurtherTheory.StolzTeichner.SuperPlane
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneModel

/-!
# Charts on open pieces of the super Euclidean plane

Smooth complex functions on an open piece of the product of a superdomain with the super Euclidean
plane that have a smooth inverse over the parameters give charts of families of super Euclidean
surfaces.

## Main definitions

* `FurtherTheory.CSManifold.planeChart q D hF`: the coordinates given by a smooth complex function.

## Main results

* `FurtherTheory.CSManifold.existsUnique_toPlane`: morphisms into an open piece.
* `FurtherTheory.CSManifold.isOpenEmbedding_planeChart`: such coordinates are charts.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

open Supermanifold (openImage openImage_mono)

section

variable {T M N : CSManifold.{u}}

theorem top_le_comap {g : Hom T M} {U : Opens M.space} (hg : ∀ t, g t ∈ U) :
    ⊤ ≤ Opens.comap g.toContinuousMap U :=
  fun t _ => hg t

/-- The pullback of functions on an open set that contains the values of a morphism. -/
def Hom.onOpen (g : Hom T M) (U : Opens M.space) (hg : ∀ t, g t ∈ U) :
    ComplexSuperalgebra.Hom (M.functions U) (T.functions ⊤) :=
  (T.restrict (top_le_comap hg)).comp (g.pullback U)

theorem Hom.onOpen_comp (f : Hom M N) (U : Opens N.space) (hf : ∀ x, f x ∈ U) (g : Hom T M)
    (a : N.functions U) :
    (f.comp g).onOpen U (fun t => hf (g t)) a = g.onGlobal (f.onOpen U hf a) := by
  change T.restrict _ (g.pullback (Opens.comap f.toContinuousMap U) (f.pullback U a)) =
    T.restrict _ (g.pullback ⊤ (M.restrict (top_le_comap hf) (f.pullback U a)))
  rw [g.pullback_restrict, T.restrict_restrict]

theorem pullback_eq_restrict_iff {U : Opens M.space} (c : PlanePoint M U) (g : Hom T M)
    (hg : ∀ t, g t ∈ U) (m : PlanePoint T ⊤) : c.pullback g = m.restrict le_top ↔
      g.onOpen U hg c.z = m.z ∧ g.onOpen U hg c.zbar = m.zbar ∧ g.onOpen U hg c.θ = m.θ := by
  have key : ∀ (a : M.functions U) (b : T.functions ⊤),
      g.pullback U a = T.restrict le_top b ↔ g.onOpen U hg a = b := fun a b => by
    constructor
    · intro h
      change T.restrict (top_le_comap hg) (g.pullback U a) = b
      rw [h, T.restrict_restrict, T.restrict_refl]
    · rintro rfl
      change _ = T.restrict le_top (T.restrict (top_le_comap hg) (g.pullback U a))
      rw [T.restrict_restrict, T.restrict_refl]
  rw [PlanePoint.ext_iff]
  exact and_congr (key _ _) (and_congr (key _ _) (key _ _))

end

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}

theorem hasValue_ofSmooth {n r : ℕ} {W : Opens (EuclideanSpace ℝ (Fin n))} {U : Opens W}
    (f : smoothFunctions (openImage U)) (x : W) (hx : x ∈ U) :
    (superDomain n r W).HasValue (U := U) (ofSmooth r f) x (f.1 ⟨x.1, x, hx, rfl⟩) := fun d hd => by
  let g : U → openImage U := fun y => ⟨y.1.1, y.1, y.2, rfl⟩
  have hg : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let U₁ : Opens W := ⟨Subtype.val '' {y : U | f.1 (g y) ≠ d},
    U.2.isOpenMap_subtype_val _ (isOpen_ne.preimage (f.2.continuous.comp hg))⟩
  refine ⟨U₁, ?_, ⟨⟨x, hx⟩, hd.symm, rfl⟩, isUnit_of_forall_ne (I := openImage U₁) _ ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rintro ⟨_, _, ⟨y, hy, rfl⟩, rfl⟩
    change ExteriorAlgebra.algebraMapInv (algebraMap ℂ _ (f.1 (g y)) - algebraMap ℂ _ d) ≠ 0
    rw [map_sub, AlgHom.commutes, AlgHom.commutes]
    exact sub_ne_zero.2 hy

/-- The open set of a plane domain given by an open set of pairs. -/
def pairOpens (q : ℕ) (D U : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) :
    Opens (planeDomain q D).space :=
  ⟨{x : joinOpens D | splitPlane p x.1 ∈ U},
    U.2.preimage ((splitPlane p).continuous.comp continuous_subtype_val)⟩

/-- A smooth function of the parameters and a complex number as a function on a plane domain. -/
def planeFunction (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ))
    {U : Opens (EuclideanSpace ℝ (Fin p) × ℂ)} {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F U) : (planeDomain q D).functions (pairOpens q D U) :=
  ofSmooth (q + 1) ⟨fun x : openImage (pairOpens q D U) => F (splitPlane p x.1),
    mem_smoothFunctions (F := fun x => F (splitPlane p x)) fun x hx =>
      (hF.contDiffAt (U.2.mem_nhds (mem_openImage ⟨x, hx⟩).2)).comp x
        (splitPlane p).contDiff.contDiffAt⟩

theorem hasValue_planeFunction {U : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F U) (x : joinOpens D)
    (hx : splitPlane p x.1 ∈ U) :
    (planeDomain q D).HasValue (planeFunction q D hF) x (F (splitPlane p x.1)) :=
  hasValue_ofSmooth _ x hx

theorem contDiffOn_conj {U : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun x => starRingEnd ℂ (F x)) U :=
  Complex.conjCLE.contDiff.comp_contDiffOn hF

/-- The coordinates on an open set of a plane domain given by a smooth complex function and the last
odd coordinate. -/
def planeChart (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ))
    {U : Opens (EuclideanSpace ℝ (Fin p) × ℂ)} {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F U) : PlaneChart (planeDomain q D) :=
  ⟨pairOpens q D U,
    { z := planeFunction q D hF
      zbar := planeFunction q D (contDiffOn_conj hF)
      θ := (planeDomain q D).restrict le_top (oddCoord (Fin.last q))
      parity_z := Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
      parity_zbar := Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
      parity_θ := Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)
      conj := fun x hx => ⟨_, hasValue_planeFunction hF x hx,
        hasValue_planeFunction (contDiffOn_conj hF) x hx⟩ }⟩

variable {T : CSManifold.{0}}

/-- Morphisms into a plane domain are given by a morphism to the parameters and a point of the
plane. -/
theorem existsUnique_toPlane (hD : ∀ x ∈ D, x.1 ∈ V) (f : Hom T (superDomain p q V))
    (m : PlanePoint T ⊤) (h : ∀ t, ∃ w, T.HasValue m.z t w ∧ ((f t).1, w) ∈ D) :
    ∃! g : Hom T (planeDomain q D), (planeProj q hD).comp g = f ∧ g.onGlobal (zCoord q D) = m.z ∧
      g.onGlobal (zbarCoord q D) = m.zbar ∧ g.onGlobal (oddCoord (Fin.last q)) = m.θ :=
  existsUnique_hom_planeDomain hD f m.parity_z m.parity_zbar m.parity_θ fun t => by
    obtain ⟨w, hw, hD'⟩ := h t
    obtain ⟨c, hc, hc'⟩ := m.conj t trivial
    obtain rfl := hw.unique (U := ⊤) trivial hc
    exact ⟨w, hw, hc', hD'⟩

theorem contMDiff_fibre {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F D) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 2))) ∞
      fun x : joinOpens D => (splitPlane p).symm ((splitPlane p x.1).1, F (splitPlane p x.1)) :=
  fun x => contMDiffAt_subtype_iff (f := fun x : EuclideanSpace ℝ (Fin (p + 2)) =>
      (splitPlane p).symm ((splitPlane p x).1, F (splitPlane p x))).2
    (ContDiffAt.contMDiffAt ((splitPlane p).symm.contDiff.contDiffAt.comp x.1
      (((splitPlane p).contDiff.fst.contDiffAt).prodMk
        ((hF.contDiffAt (D.2.mem_nhds x.2)).comp x.1 (splitPlane p).contDiff.contDiffAt))))

theorem symm_mem_joinOpens {y : EuclideanSpace ℝ (Fin p) × ℂ} (hy : y ∈ D) :
    (splitPlane p).symm y ∈ joinOpens D := by
  change splitPlane p ((splitPlane p).symm y) ∈ D
  rwa [ContinuousLinearEquiv.apply_symm_apply]

/-- The morphism over the parameters given by a smooth complex function. -/
def fibreMap (q : ℕ) {D D' : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F D)
    (h : ∀ x ∈ D, (x.1, F x) ∈ D') : Hom (planeDomain q D) (planeDomain q D') :=
  domainMap .id ⟨fun x => ⟨(splitPlane p).symm ((splitPlane p x.1).1, F (splitPlane p x.1)),
    symm_mem_joinOpens (h _ x.2)⟩, (contMDiff_fibre hF).continuous.subtype_mk _⟩
    (contMDiff_fibre hF)

theorem planeProj_comp_fibreMap {D' : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F D) (h : ∀ x ∈ D, (x.1, F x) ∈ D')
    (hD : ∀ x ∈ D, x.1 ∈ V) (hD' : ∀ x ∈ D', x.1 ∈ V) :
    (planeProj q hD').comp (fibreMap q hF h) = planeProj q hD := by
  refine hom_ext (fun i => ?_) fun j => ?_
  · rw [Hom.onGlobal_comp, planeProj_evenCoord, planeProj_evenCoord]
    refine Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans ?_)
    refine congrArg (fun r : ℝ => algebraMap ℂ (ExteriorAlgebra ℂ (Fin (q + 1) → ℂ)) r) ?_
    exact Fin.append_left ((splitPlane p x.1).1 : Fin p → ℝ) _ i
  · rw [Hom.onGlobal_comp, planeProj_oddCoord, planeProj_oddCoord]
    exact Subtype.ext (funext fun x => ExteriorAlgebra.map_apply_ι _ _)

theorem fibreMap_comp {D' D'' : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F F' G : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} {hF : ContDiffOn ℝ ∞ F D}
    {h : ∀ x ∈ D, (x.1, F x) ∈ D'} {hF' : ContDiffOn ℝ ∞ F' D'} {h' : ∀ x ∈ D', (x.1, F' x) ∈ D''}
    {hG : ContDiffOn ℝ ∞ G D} {hg : ∀ x ∈ D, (x.1, G x) ∈ D''}
    (e : ∀ x ∈ D, F' (x.1, F x) = G x) :
    (fibreMap q hF' h').comp (fibreMap q hF h) = fibreMap q hG hg :=
  domainMap_comp (contMDiff_fibre hF') (contMDiff_fibre hF) (contMDiff_fibre hG) fun x =>
    Subtype.ext (by
      change (splitPlane p).symm ((splitPlane p ((splitPlane p).symm _)).1,
        F' (splitPlane p ((splitPlane p).symm _))) = (splitPlane p).symm _
      rw [ContinuousLinearEquiv.apply_symm_apply, e _ x.2])

/-- A smooth complex function with a smooth inverse over the parameters gives a chart. -/
theorem isOpenEmbedding_planeChart {U O : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F E : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F U) (hE : ContDiffOn ℝ ∞ E O)
    (hU : U ≤ D) (h₁ : ∀ x ∈ U, (x.1, F x) ∈ O) (h₂ : ∀ x ∈ O, (x.1, E x) ∈ U)
    (h₃ : ∀ x ∈ U, E (x.1, F x) = x.2) (h₄ : ∀ x ∈ O, F (x.1, E x) = x.2)
    (hD : ∀ x ∈ D, x.1 ∈ V) : (planeChart q D hF).IsOpenEmbedding (planeProj q hD) := by
  have hO : ∀ x ∈ O, x.1 ∈ V := fun x hx => hD (x.1, E x) (hU (h₂ x hx))
  let φ : Hom (planeDomain q O) (planeDomain q D) := fibreMap q hE fun x hx => hU (h₂ x hx)
  have hφ : ∀ x, φ x ∈ pairOpens q D U := fun x => by
    change splitPlane p ((splitPlane p).symm _) ∈ U
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h₂ _ x.2
  have hφF : ∀ x : openImage (⊤ : Opens (joinOpens O)), F (splitPlane p ((splitPlane p).symm
      ((splitPlane p x.1).1, E (splitPlane p x.1)))) = (splitPlane p x.1).2 := fun x => by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h₄ _ (mem_openImage x).1
  have hz : φ.onOpen (pairOpens q D U) hφ (planeChart q D hF).coords.z = zCoord q O :=
    Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans
      ((congrArg _ (hφF x)).trans (zCoord_apply x).symm))
  have hzbar : φ.onOpen (pairOpens q D U) hφ (planeChart q D hF).coords.zbar = zbarCoord q O :=
    Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans
      ((congrArg (fun c => algebraMap ℂ _ (starRingEnd ℂ c)) (hφF x)).trans
        (zbarCoord_apply x).symm))
  have hθ : φ.onOpen (pairOpens q D U) hφ (planeChart q D hF).coords.θ = oddCoord (Fin.last q) :=
    Subtype.ext (funext fun x => ExteriorAlgebra.map_apply_ι _ _)
  refine ⟨{x | (x.1.1, x.2) ∈ O}, O.2.preimage (by fun_prop), fun y hy => ⟨_,
    hasValue_planeFunction hF y hy, h₁ _ hy⟩, fun T f m hm => ?_⟩
  obtain ⟨g₀, ⟨hg₁, hg₂, hg₃, hg₄⟩, hu⟩ := existsUnique_toPlane hO f m hm
  refine ⟨φ.comp g₀, ⟨fun t => hφ (g₀ t), ?_, ?_⟩, fun g ⟨hgU, hgf, hgm⟩ => ?_⟩
  · rw [← hg₁, ← planeProj_comp_fibreMap hE (fun x hx => hU (h₂ x hx)) hO hD]
    rfl
  · exact (pullback_eq_restrict_iff _ _ (fun t => hφ (g₀ t)) _).2
      ⟨(Hom.onOpen_comp φ _ hφ g₀ _).trans ((congrArg g₀.onGlobal hz).trans hg₂),
        (Hom.onOpen_comp φ _ hφ g₀ _).trans ((congrArg g₀.onGlobal hzbar).trans hg₃),
        (Hom.onOpen_comp φ _ hφ g₀ _).trans ((congrArg g₀.onGlobal hθ).trans hg₄)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, φ.comp k = g := by
      obtain ⟨h, rfl, -⟩ := existsUnique_factor (joinOpens_mono hU) g hgU
      refine ⟨(fibreMap q hF h₁).comp h, ?_⟩
      refine Eq.trans (b := (φ.comp (fibreMap q hF h₁)).comp h) rfl
        (congrArg (fun f : Hom (planeDomain q U) (planeDomain q D) => f.comp h) ?_)
      have hx : ∀ x ∈ joinOpens U, (splitPlane p).symm ((splitPlane p ((splitPlane p).symm
          ((splitPlane p x).1, F (splitPlane p x)))).1, E (splitPlane p ((splitPlane p).symm
            ((splitPlane p x).1, F (splitPlane p x))))) = x := fun x hx => by
        rw [ContinuousLinearEquiv.apply_symm_apply, h₃ _ hx]
        exact (splitPlane p).symm_apply_apply x
      exact domainMap_comp _ _ _ fun x => Subtype.ext (hx x.1 x.2)
    obtain ⟨k₁, k₂, k₃⟩ := (pullback_eq_restrict_iff _ _ hgU _).1 hgm
    refine congrArg φ.comp (hu k ⟨?_, ?_, ?_, ?_⟩)
    · rw [← hgf, ← planeProj_comp_fibreMap hE (fun x hx => hU (h₂ x hx)) hO hD]
      rfl
    · exact (congrArg k.onGlobal hz).symm.trans ((Hom.onOpen_comp φ _ hφ k _).symm.trans k₁)
    · exact (congrArg k.onGlobal hzbar).symm.trans ((Hom.onOpen_comp φ _ hφ k _).symm.trans k₂)
    · exact (congrArg k.onGlobal hθ).symm.trans ((Hom.onOpen_comp φ _ hφ k _).symm.trans k₃)

end FurtherTheory.CSManifold

end
