/-
Cochains modulo two near parts of a curve that are dual to it.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.InstantonFloer.Admissible.FlatBoxes

/-!
# Local duals of a curve

A curve in a 3-manifold has boxes: open copies of the product of the line and the plane that meet it
in the line.  A cochain modulo two on an open set is a local dual of the curve if it is a cocycle
relative to the complement of the curve and not exact on the boxes.  Local duals exist near every
point, they are unique there up to coboundaries, and so they can be glued along finite sets of
points.

## Main definitions

* `RefinedNotions.IsBox`: the boxes.
* `RefinedNotions.IsLocalDual`: the local duals.

## Main results

* `RefinedNotions.IsLocalDual.union`: two local duals with an exact difference.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace RefinedNotions

universe u v w

section Gluing

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {S U V : Set X} {n : ℕ}

/-- Relative cocycles on two open sets whose difference is exact on the intersection come from one
on the union. -/
theorem exists_gluedCocycle (hS : IsOpen S) (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : singularCochain X A (n + 1)} {η : singularCochain X A n}
    (hφ : IsVanishingOn (singularCoboundary R X A (n + 1) φ) U) (hφS : IsVanishingOn φ (S ∩ U))
    (hψ : IsVanishingOn (singularCoboundary R X A (n + 1) ψ) V) (hψS : IsVanishingOn ψ (S ∩ V))
    (hη : IsVanishingOn η S)
    (h : IsVanishingOn (φ - ψ - singularCoboundary R X A n η) (U ∩ V)) :
    ∃ χ : singularCochain X A (n + 1), IsVanishingOn (singularCoboundary R X A (n + 1) χ) (U ∪ V) ∧
      IsVanishingOn χ (S ∩ (U ∪ V)) ∧
        IsVanishingOn (χ - (φ - singularCoboundary R X A n η)) U ∧ IsVanishingOn (χ - ψ) V := by
  classical
  let φ' : singularCochain X A (n + 1) := φ - singularCoboundary R X A n η
  let φ₀ : singularCochain X A (n + 1) := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ U then φ' σ else ψ σ
  have hU₀ : IsVanishingOn (φ₀ - φ') U := fun σ hσ => by
    show φ₀ σ - φ' σ = 0
    rw [show φ₀ σ = φ' σ from if_pos hσ, sub_self]
  have hV₀ : IsVanishingOn (φ₀ - ψ) V := fun σ hσ => by
    show φ₀ σ - ψ σ = 0
    by_cases h' : ∀ t, SingularSimplex.toMap σ t ∈ U
    · rw [show φ₀ σ = φ' σ from if_pos h', ← h σ fun t => ⟨h' t, hσ t⟩]
      exact sub_right_comm _ _ _
    · rw [show φ₀ σ = ψ σ from if_neg h', sub_self]
  have hφ' : IsVanishingOn (singularCoboundary R X A (n + 1) φ') U := by
    rw [map_sub, singularCoboundary_sq_apply, sub_zero]
    exact hφ
  have hd : ∀ {T : Set X} {θ θ' : singularCochain X A (n + 1)},
      IsVanishingOn (singularCoboundary R X A (n + 1) θ) T → IsVanishingOn (θ' - θ) T →
        IsVanishingOn (singularCoboundary R X A (n + 1) θ') T := fun {T θ θ'} h1 h2 => by
    rw [← sub_add_cancel θ' θ, map_add]
    exact (h2.singularCoboundary R).add h1
  obtain ⟨Ψ, hΨd, hΨU, hΨV⟩ :=
    exists_isVanishingOn_coboundary_union hU hV φ₀ (hd hφ' hU₀) (hd hψ hV₀)
  have hΨU' : IsVanishingOn (Ψ - φ') U := by
    rw [← sub_add_sub_cancel Ψ φ₀]
    exact hΨU.add hU₀
  have hΨV' : IsVanishingOn (Ψ - ψ) V := by
    rw [← sub_add_sub_cancel Ψ φ₀]
    exact hΨV.add hV₀
  have hSU : IsVanishingOn Ψ (S ∩ U) := by
    rw [← sub_add_cancel Ψ φ']
    exact (hΨU'.mono inter_subset_right).add
      (hφS.sub ((hη.singularCoboundary R).mono inter_subset_left))
  have hSV : IsVanishingOn Ψ (S ∩ V) := by
    rw [← sub_add_cancel Ψ ψ]
    exact (hΨV'.mono inter_subset_right).add hψS
  obtain ⟨ζ, hζU, hζV, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) (hS.inter hU)
    (hS.inter hV) Ψ hSU hSV
    (hΨd.mono (union_subset_union inter_subset_right inter_subset_right))
  let ζ' : singularCochain X A n := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ S then ζ σ else 0
  have hT : ∀ T : Set X, IsVanishingOn ζ (S ∩ T) → IsVanishingOn ζ' T := fun T h σ hσ => by
    by_cases hS : ∀ t, SingularSimplex.toMap σ t ∈ S
    · rw [show ζ' σ = ζ σ from if_pos hS]
      exact h σ fun t => ⟨hS t, hσ t⟩
    · exact if_neg hS
  have hζ' : IsVanishingOn (ζ' - ζ) S := fun σ hσ => by
    show ζ' σ - ζ σ = 0
    rw [show ζ' σ = ζ σ from if_pos hσ, sub_self]
  refine ⟨Ψ - singularCoboundary R X A n ζ', ?_, ?_, ?_, ?_⟩
  · rw [map_sub, singularCoboundary_sq_apply, sub_zero]
    exact hΨd
  · rw [show Ψ - singularCoboundary R X A n ζ' = Ψ - singularCoboundary R X A n ζ -
      singularCoboundary R X A n (ζ' - ζ) by rw [map_sub]; abel, inter_union_distrib_left]
    exact hζ.sub ((hζ'.singularCoboundary R).mono
      (union_subset inter_subset_left inter_subset_left))
  · rw [sub_right_comm]
    exact hΨU'.sub ((hT U hζU).singularCoboundary R)
  · rw [sub_right_comm]
    exact hΨV'.sub ((hT V hζV).singularCoboundary R)

end Gluing

variable {Y : Type} [TopologicalSpace Y] {Z U V : Set Y}

/-- A *box* of the subset `Z`: an open copy of the product of the line and the plane that meets `Z`
in the line. -/
def IsBox (Z : Set Y) (P : C(ℝ × (Fin 2 → ℝ), Y)) : Prop :=
  IsOpenEmbedding P ∧ ∀ z, P z ∈ Z ↔ z.2 = 0

/-- The cochain `φ` is a *local dual* of `Z` on `V`: it is there a cocycle relative to the
complement of `Z`, and not exact on the boxes. -/
def IsLocalDual (Z V : Set Y) (φ : singularCochain Y (ZMod 2) 2) : Prop :=
  IsVanishingOn (singularCoboundary (ZMod 2) Y (ZMod 2) 2 φ) V ∧ IsVanishingOn φ (Zᶜ ∩ V) ∧
    ∀ P, IsBox Z P → range P ⊆ V → singularCochainMap (ZMod 2) (ZMod 2) 2 P φ ∉
      relativeCoboundaries (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2

theorem IsBox.mapsTo {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P) :
    MapsTo P (Prod.snd ⁻¹' {0}ᶜ) Zᶜ := fun z hz h => hz ((hP.2 z).1 h)

/-- The restriction of a local dual to a box is a relative cocycle. -/
theorem IsLocalDual.mem_relativeCocycles {φ : singularCochain Y (ZMod 2) 2} (h : IsLocalDual Z V φ)
    {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P) (hV : range P ⊆ V) :
    singularCochainMap (ZMod 2) (ZMod 2) 2 P φ ∈
      relativeCocycles (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    (h.2.1.singularCochainMap (ZMod 2) P) σ fun t => ⟨hP.mapsTo (hσ t), hV (mem_range_self _)⟩,
    mem_singularCocycles_iff.2 ?_⟩
  rw [← singularCochainMap_singularCoboundary, ← isVanishingOn_univ_iff]
  exact (h.1.singularCochainMap (ZMod 2) P).mono fun z _ => hV (mem_range_self z)

theorem IsLocalDual.mono {φ : singularCochain Y (ZMod 2) 2} (h : IsLocalDual Z V φ) (hU : U ⊆ V) :
    IsLocalDual Z U φ :=
  ⟨h.1.mono hU, h.2.1.mono (inter_subset_inter_right _ hU),
    fun P hP hPU => h.2.2 P hP (hPU.trans hU)⟩

/-- A cochain that restricts to zero on a box vanishes there. -/
private theorem IsBox.isVanishingOn {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P) {n : ℕ}
    {φ : singularCochain Y (ZMod 2) n} (h : singularCochainMap (ZMod 2) (ZMod 2) n P φ = 0) :
    IsVanishingOn φ (range P) :=
  mem_relativeCochains_iff_forall.1
    (mem_relativeCochains_range_of_singularCochainMap_eq_zero hP.1.isEmbedding h)

/-- The extension by zero of a relative cochain of a box vanishes off `Z`. -/
private theorem IsBox.isVanishingOn_extend {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P) {n : ℕ}
    {φ : singularCochain (ℝ × (Fin 2 → ℝ)) (ZMod 2) n}
    (h : φ ∈ relativeCochains (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) n) :
    IsVanishingOn (singularCochainExtend (ZMod 2) (ZMod 2) n P φ) Zᶜ :=
  mem_relativeCochains_iff_forall.1 (singularCochainExtend_mem_relativeCochains (T := Zᶜ) n P
    hP.1.injective (fun z hz h => hz ((hP.2 z).2 h)) h)

/-- There is a local dual on every box. -/
theorem IsBox.exists_isLocalDual {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P) :
    ∃ φ, IsLocalDual Z (range P) φ := by
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (relativeCohomology.map (ZMod 2) (ZMod 2) 2
    toPlane mapsTo_toPlane (relativeCohomology.euclideanGenerator (ZMod 2) 2))
  have hres := singularCochainMap_singularCochainExtend (R := ZMod 2) 2 P hP.1.injective g.1
  refine ⟨singularCochainExtend (ZMod 2) (ZMod 2) 2 P g, hP.isVanishingOn ?_,
    (hP.isVanishingOn_extend g.2.1).mono inter_subset_left, fun Q hQ hQP h => ?_⟩
  · rw [singularCochainMap_singularCoboundary, hres]
    exact g.2.2
  -- the other box inside the first one
  let G : C(ℝ × (Fin 2 → ℝ), ℝ × (Fin 2 → ℝ)) :=
    ⟨fun z => hP.1.isEmbedding.toHomeomorph.symm ⟨Q z, hQP (mem_range_self z)⟩,
      hP.1.isEmbedding.toHomeomorph.symm.continuous.comp (Q.continuous.subtype_mk _)⟩
  have hG : P.comp G = Q := ContinuousMap.ext fun z =>
    congrArg Subtype.val (hP.1.isEmbedding.toHomeomorph.apply_symm_apply ⟨Q z, _⟩)
  have hG0 : ∀ z, (G z).2 = 0 ↔ z.2 = 0 := fun z => by
    rw [← hP.2, ← hQ.2, ← hG]
    rfl
  have hG' : MapsTo G (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ) := fun z hz h => hz ((hG0 z).1 h)
  have hPG : IsOpenEmbedding (P.comp G) := hG ▸ hQ.1
  refine map_ne_zero_of_isOpenEmbedding (.of_comp G hP.1 hPG) hG0 hG'
    (hg ▸ map_toPlane_euclideanGenerator_ne_zero) ?_
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  rwa [← hG, singularCochainMap_comp, LinearMap.comp_apply, hres] at h

/-- Two local duals agree near the points of a box, up to a coboundary. -/
theorem IsBox.exists_isVanishingOn_sub {P : C(ℝ × (Fin 2 → ℝ), Y)} (hP : IsBox Z P)
    {φ ψ : singularCochain Y (ZMod 2) 2} (hφ : IsLocalDual Z (range P) φ)
    (hψ : IsLocalDual Z (range P) ψ) :
    ∃ η : singularCochain Y (ZMod 2) 1, IsVanishingOn η Zᶜ ∧
      IsVanishingOn (φ - ψ - singularCoboundary (ZMod 2) Y (ZMod 2) 1 η) (range P) := by
  have key : ∀ {θ : singularCochain Y (ZMod 2) 2} (h : IsLocalDual Z (range P) θ),
      (Submodule.Quotient.mk ⟨_, h.mem_relativeCocycles hP subset_rfl⟩ :
        relativeCohomology (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2) =
          relativeCohomology.map (ZMod 2) (ZMod 2) 2 toPlane mapsTo_toPlane
            (relativeCohomology.euclideanGenerator (ZMod 2) 2) := fun h =>
    eq_map_toPlane_of_ne_zero fun h0 =>
      h.2.2 P hP subset_rfl ((relativeCohomology.mk_eq_zero_iff _).1 h0)
  have h1 := (key hφ).trans (key hψ).symm
  rw [relativeCohomology.mk_eq_mk_iff] at h1
  obtain ⟨θ, hθ, h2⟩ := mem_relativeCoboundaries_succ_iff.1 h1
  refine ⟨singularCochainExtend (ZMod 2) (ZMod 2) 1 P θ, hP.isVanishingOn_extend hθ,
    hP.isVanishingOn ?_⟩
  rw [map_sub, map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend 1 P hP.1.injective, h2]
  exact sub_self _

/-- **Two local duals** whose difference is exact on the intersection can be glued. -/
theorem IsLocalDual.union (hZ : IsClosed Z) (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : singularCochain Y (ZMod 2) 2} (hφ : IsLocalDual Z U φ) (hψ : IsLocalDual Z V ψ)
    {η : singularCochain Y (ZMod 2) 1} (hη : IsVanishingOn η Zᶜ)
    (h : IsVanishingOn (φ - ψ - singularCoboundary (ZMod 2) Y (ZMod 2) 1 η) (U ∩ V)) :
    ∃ χ, IsLocalDual Z (U ∪ V) χ := by
  obtain ⟨χ, h1, h2, h3, h4⟩ :=
    exists_gluedCocycle hZ.isOpen_compl hU hV hφ.1 hφ.2.1 hψ.1 hψ.2.1 hη h
  refine ⟨χ, h1, h2, fun P hP hPV hχ => ?_⟩
  -- restrict the box to a smaller one, in one of the two sets
  have key : ∀ (W : Set Y) (θ : singularCochain Y (ZMod 2) 2) (η : singularCochain Y (ZMod 2) 1),
      IsOpen W → IsLocalDual Z W θ → IsVanishingOn η Zᶜ →
        IsVanishingOn (χ - (θ - singularCoboundary (ZMod 2) Y (ZMod 2) 1 η)) W → P 0 ∉ W := by
    intro W θ η hW hθ hη h hPW
    obtain ⟨G, hG, hGW, -, hG0, hG', -⟩ := exists_smallBox (a := 0)
      ((hW.preimage P.continuous).mem_nhds hPW)
    have hPG : IsBox Z (P.comp G) := ⟨hP.1.comp hG, fun z => (hP.2 _).trans
      ⟨fun h => by_contra fun hz => hG' hz h, hG0 z⟩⟩
    have hPGW : range (P.comp G) ⊆ W := by
      rintro _ ⟨z, rfl⟩
      exact hGW (mem_range_self z)
    obtain ⟨ζ, hζ, hζχ⟩ := mem_relativeCoboundaries_succ_iff.1 hχ
    refine hθ.2.2 _ hPG hPGW (mem_relativeCoboundaries_succ_iff.2 ⟨singularCochainMap (ZMod 2)
      (ZMod 2) 1 G ζ + singularCochainMap (ZMod 2) (ZMod 2) 1 (P.comp G) η,
      Submodule.add_mem _ ?_ ?_, ?_⟩)
    · have h5 : IsVanishingOn ζ (Prod.snd ⁻¹' {0}ᶜ) := mem_relativeCochains_iff_forall.1 hζ
      exact mem_relativeCochains_iff_forall.2 ((h5.singularCochainMap (ZMod 2) G).mono hG')
    · exact mem_relativeCochains_iff_forall.2
        ((hη.singularCochainMap (ZMod 2) (P.comp G)).mono hPG.mapsTo)
    · have h5 := isVanishingOn_univ_iff.1
        ((h.singularCochainMap (ZMod 2) (P.comp G)).mono fun z _ => hPGW (mem_range_self z))
      rw [map_sub, map_sub, sub_eq_zero, eq_sub_iff_add_eq, singularCochainMap_singularCoboundary]
        at h5
      rw [map_add, ← h5, add_left_inj, singularCochainMap_comp, LinearMap.comp_apply, ← hζχ,
        singularCochainMap_singularCoboundary]
  rcases hPV (mem_range_self 0) with h0 | h0
  · exact key U φ η hU hφ hη h3 h0
  · exact key V ψ 0 hV hψ (isVanishingOn_zero _ _) (by rwa [map_zero, sub_zero]) h0

end RefinedNotions

end
