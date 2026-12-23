/-
The Euler characteristic of two closed sets glued along collared parts.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.EulerFlowCollar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval

/-!
# The Euler characteristic of closed sets with deformation neighbourhoods

A set `N` deforms to `C` when it contains `C` and a homotopy of `N` ends in `C` and fixes it.
When neighbourhoods of the common part of two closed sets deform to it, the Mayer–Vietoris
sequence gives the Euler characteristic of the union by inclusion–exclusion.

## Main definitions

* `HandleCalculus.HasFiniteEuler`: homology of finite type with a given Euler characteristic.
* `HandleCalculus.DeformsTo`: a deformation of a set to a subset, fixing it.

## Main results

* `HandleCalculus.DeformsTo.union`: deformations of two relatively closed parts fit together.
* `HandleCalculus.exists_deformsTo_of_collar`: a collar gives deformation neighbourhoods.
* `HandleCalculus.exists_cover_union`: an open cover of the union of two closed sets.
* `HandleCalculus.hasFiniteEuler_union`: inclusion–exclusion for two closed sets.
* `HandleCalculus.exists_cover_side`: a cover from a neighbourhood on one side only.
-/

open Set Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace HandleCalculus

/-- The integral homology of the space is of finite type and its Euler characteristic is `a`. -/
def HasFiniteEuler (X : Type) [TopologicalSpace X] (a : ℤ) : Prop :=
  ∃ N, IsHomologyFinite X N ∧ eulerCharacteristic X = a

section Spaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a b c : ℤ}

/-- The Euler characteristic is the given number. -/
theorem HasFiniteEuler.eq (h : HasFiniteEuler X a) : eulerCharacteristic X = a :=
  h.elim fun _ h => h.2

/-- The number passes along homotopy equivalences. -/
theorem HasFiniteEuler.of_homotopyEquiv (h : HasFiniteEuler Y a)
    (e : ContinuousMap.HomotopyEquiv X Y) : HasFiniteEuler X a := by
  obtain ⟨N, hN, ha⟩ := h
  exact ⟨N, hN.of_homotopyEquiv e, (eulerCharacteristic_eq_of_homotopyEquiv e).trans ha⟩

/-- The number passes along homeomorphisms. -/
theorem HasFiniteEuler.of_homeomorph (h : HasFiniteEuler Y a) (e : X ≃ₜ Y) : HasFiniteEuler X a :=
  h.of_homotopyEquiv e.toHomotopyEquiv

/-- A contractible factor does not change the number. -/
theorem HasFiniteEuler.prod_contractible [ContractibleSpace Y] (h : HasFiniteEuler X a) :
    HasFiniteEuler (X × Y) a := by
  obtain ⟨N, hN, ha⟩ := h
  obtain ⟨h1, h2⟩ := hN.prod_of_contractibleSpace (Y := Y)
  exact ⟨N, h1, h2.trans ha⟩

/-- Inclusion–exclusion for a cover by open sets. -/
theorem HasFiniteEuler.of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (fU : HasFiniteEuler U a) (fV : HasFiniteEuler V b)
    (fI : HasFiniteEuler ↥(U ∩ V) c) : HasFiniteEuler X (a + b - c) := by
  obtain ⟨m, hm, rfl⟩ := fU
  obtain ⟨n, hn, rfl⟩ := fV
  obtain ⟨p, hp, rfl⟩ := fI
  obtain ⟨h1, h2⟩ := IsHomologyFinite.of_cover U V (by rw [hU.interior_eq, hV.interior_eq, hUV])
    (hm.mono (le_max_left m (max n p))) (hn.mono ((le_max_left n p).trans (le_max_right m _)))
    (hp.mono ((le_max_right n p).trans (le_max_right m _)))
  exact ⟨_, h1, h2⟩

end Spaces

section Subsets

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N N₁ N₂ C C₁ C₂ A B : Set X}

/-- The set `N` deforms to its subset `C` by a homotopy inside `N` that fixes `C`. -/
def DeformsTo (N C : Set X) : Prop :=
  C ⊆ N ∧ ∃ H : C(N × I, N), (∀ x, H (x, 0) = x) ∧ (∀ x, (H (x, 1) : X) ∈ C) ∧
    ∀ x : N, (x : X) ∈ C → ∀ t, H (x, t) = x

/-- A set deforms to itself. -/
theorem DeformsTo.refl (C : Set X) : DeformsTo C C :=
  ⟨subset_rfl, ContinuousMap.fst, fun _ => rfl, fun x => x.2, fun _ _ _ => rfl⟩

/-- A set has the homotopy type of the subset to which it deforms. -/
theorem DeformsTo.nonempty_homotopyEquiv (h : DeformsTo N C) :
    Nonempty (ContinuousMap.HomotopyEquiv N C) := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  exact ⟨(homotopyEquivOfDeformation hsub H h0 h1 hfix).symm⟩

/-- A set that deforms to another has its number. -/
theorem DeformsTo.hasFiniteEuler (h : DeformsTo N C) {a : ℤ} (hC : HasFiniteEuler C a) :
    HasFiniteEuler N a :=
  h.nonempty_homotopyEquiv.elim hC.of_homotopyEquiv

/-- Deformations are carried by embeddings. -/
theorem DeformsTo.image {f : X → Y} (hf : IsEmbedding f) (h : DeformsTo N C) :
    DeformsTo (f '' N) (f '' C) := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  let e : N ≃ₜ f '' N := hf.homeomorphImage N
  have he : ∀ x : N, (e x : Y) = f x := fun x => rfl
  refine ⟨image_mono hsub, ⟨fun p => e (H (e.symm p.1, p.2)), by fun_prop⟩,
    fun y => ?_, fun y => ?_, fun y hy t => ?_⟩
  · show e (H (e.symm y, 0)) = y
    rw [h0, e.apply_symm_apply]
  · exact ⟨_, h1 _, (he _).symm⟩
  · have hC : ((e.symm y : N) : X) ∈ C := by
      obtain ⟨x, hx, hxy⟩ := hy
      rwa [← hf.injective (hxy.trans ((congrArg Subtype.val (e.apply_symm_apply y)).symm.trans
        (he _)))]
    show e (H (e.symm y, t)) = y
    rw [hfix _ hC, e.apply_symm_apply]

/-- Deformations are carried back by embeddings. -/
theorem DeformsTo.preimage {f : X → Y} (hf : IsEmbedding f) {M D : Set Y} (h : DeformsTo M D)
    (hM : M ⊆ range f) : DeformsTo (f ⁻¹' M) (f ⁻¹' D) := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  let e : ↥(f ⁻¹' M) ≃ₜ M := (hf.homeomorphImage (f ⁻¹' M)).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hM))
  have he : ∀ x : ↥(f ⁻¹' M), (e x : Y) = f x := fun x => rfl
  refine ⟨preimage_mono hsub, ⟨fun p => e.symm (H (e p.1, p.2)), by fun_prop⟩,
    fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · show e.symm (H (e x, 0)) = x
    rw [h0, e.symm_apply_apply]
  · show f (e.symm (H (e x, 1))) ∈ D
    rw [← he, e.apply_symm_apply]
    exact h1 _
  · show e.symm (H (e x, t)) = x
    rw [hfix _ ((he x).symm ▸ hx), e.symm_apply_apply]

/-- A convex interval contracts to zero beside a deformation. -/
theorem DeformsTo.prod {J : Set ℝ} (hJ : Convex ℝ J) (h0J : (0 : ℝ) ∈ J) (h : DeformsTo N C) :
    DeformsTo (N ×ˢ (univ : Set J)) (C ×ˢ ({⟨0, h0J⟩} : Set J)) := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  have hmem : ∀ (r : J) (s : I), (1 - (s : ℝ)) * r ∈ J := fun r s => by
    simpa using hJ.smul_mem_of_zero_mem h0J r.2
      ⟨sub_nonneg.2 s.2.2, sub_le_self _ s.2.1⟩
  refine ⟨prod_mono hsub (subset_univ _),
    ⟨fun p => ⟨((H (⟨p.1.1.1, p.1.2.1⟩, p.2) : X), ⟨(1 - (p.2 : ℝ)) * p.1.1.2, hmem _ _⟩),
      (H _).2, trivial⟩, by fun_prop⟩, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, r⟩, hx, -⟩
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
    · exact congrArg Subtype.val (h0 ⟨x, hx⟩)
    · simp
  · rintro ⟨⟨x, r⟩, hx, -⟩
    exact ⟨h1 ⟨x, hx⟩, mem_singleton_iff.2 (Subtype.ext (by simp))⟩
  · intro z hzC t
    obtain ⟨⟨x, r⟩, hx, hu⟩ := z
    obtain ⟨hxC, hr⟩ := hzC
    replace hr : r = ⟨0, h0J⟩ := hr
    subst hr
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
    · exact congrArg Subtype.val (hfix ⟨x, hx⟩ hxC t)
    · simp

/-- **Deformations of two parts fit together** when each part is closed in the union and both
fix the common part. -/
theorem DeformsTo.union (hA : IsClosed A) (hB : IsClosed B) (h₁ : DeformsTo N₁ C₁)
    (h₂ : DeformsTo N₂ C₂) (hN₁ : N₁ ⊆ A) (hN₂ : N₂ ⊆ B) (hNA : N₂ ∩ A ⊆ N₁)
    (hNB : N₁ ∩ B ⊆ N₂) (hC : N₁ ∩ N₂ ⊆ C₁ ∩ C₂) : DeformsTo (N₁ ∪ N₂) (C₁ ∪ C₂) := by
  classical
  obtain ⟨hs₁, H₁, h01, h11, hf₁⟩ := h₁
  obtain ⟨hs₂, H₂, h02, h12, hf₂⟩ := h₂
  have mA : ∀ x : ↥(N₁ ∪ N₂), (x : X) ∈ A → (x : X) ∈ N₁ := fun x hx =>
    x.2.elim id fun h => hNA ⟨h, hx⟩
  have mB : ∀ x : ↥(N₁ ∪ N₂), (x : X) ∈ B → (x : X) ∈ N₂ := fun x hx =>
    x.2.elim (fun h => hNB ⟨h, hx⟩) id
  have mB' : ∀ x : ↥(N₁ ∪ N₂), (x : X) ∉ A → (x : X) ∈ N₂ := fun x hx =>
    x.2.elim (fun h => absurd (hN₁ h) hx) id
  let G : ↥(N₁ ∪ N₂) × I → ↥(N₁ ∪ N₂) := fun p =>
    if hp : (p.1 : X) ∈ A then inclusion subset_union_left (H₁ (⟨_, mA p.1 hp⟩, p.2))
    else inclusion subset_union_right (H₂ (⟨_, mB' p.1 hp⟩, p.2))
  have hGB : ∀ p : ↥(N₁ ∪ N₂) × I, ∀ hp : (p.1 : X) ∈ B,
      G p = inclusion subset_union_right (H₂ (⟨_, mB p.1 hp⟩, p.2)) := fun p hp => by
    by_cases hpA : (p.1 : X) ∈ A
    · have hc := hC ⟨mA _ hpA, mB _ hp⟩
      simp only [G, dif_pos hpA, hf₁ ⟨_, mA _ hpA⟩ hc.1, hf₂ ⟨_, mB _ hp⟩ hc.2]
    · simp only [G, dif_neg hpA]
  have hcl : ∀ {K : Set X}, IsClosed K → IsClosed {p : ↥(N₁ ∪ N₂) × I | (p.1 : X) ∈ K} :=
    fun hK => hK.preimage (continuous_subtype_val.comp continuous_fst)
  have hcont : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set (↥(N₁ ∪ N₂) × I)) =
        {p | (p.1 : X) ∈ A} ∪ {p | (p.1 : X) ∈ B} from (eq_univ_of_forall fun p =>
          p.1.2.elim (fun h => Or.inl (hN₁ h)) fun h => Or.inr (hN₂ h)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl hA) (hcl hB)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h : Continuous fun p : {p : ↥(N₁ ∪ N₂) × I | (p.1 : X) ∈ A} =>
          inclusion (subset_union_left : N₁ ⊆ N₁ ∪ N₂) (H₁ (⟨_, mA p.1.1 p.2⟩, p.1.2)) :=
        (continuous_inclusion (subset_union_left : N₁ ⊆ N₁ ∪ N₂)).comp (by fun_prop)
      refine h.congr fun p => ?_
      show _ = G p.1
      simp only [G, dif_pos (show (p.1.1 : X) ∈ A from p.2)]
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h : Continuous fun p : {p : ↥(N₁ ∪ N₂) × I | (p.1 : X) ∈ B} =>
          inclusion (subset_union_right : N₂ ⊆ N₁ ∪ N₂) (H₂ (⟨_, mB p.1.1 p.2⟩, p.1.2)) :=
        (continuous_inclusion (subset_union_right : N₂ ⊆ N₁ ∪ N₂)).comp (by fun_prop)
      exact h.congr fun p => (hGB p.1 p.2).symm
  refine ⟨union_subset_union hs₁ hs₂, ⟨G, hcont⟩, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · show G (x, 0) = x
    by_cases hxA : (x : X) ∈ A
    · simp only [G, dif_pos hxA, h01]
    · simp only [G, dif_neg hxA, h02]
  · show (G (x, 1) : X) ∈ C₁ ∪ C₂
    by_cases hxA : (x : X) ∈ A
    · simp only [G, dif_pos hxA]
      exact Or.inl (h11 _)
    · simp only [G, dif_neg hxA]
      exact Or.inr (h12 _)
  · show G (x, t) = x
    rcases hx with hx | hx
    · simp only [G, dif_pos (hN₁ (hs₁ hx)), hf₁ ⟨_, mA x (hN₁ (hs₁ hx))⟩ hx]
    · rw [hGB (x, t) (hN₂ (hs₂ hx)), hf₂ ⟨_, mB x (hN₂ (hs₂ hx))⟩ hx]

/-- **A collar gives deformation neighbourhoods.**  Let `θ` embed `Y × J` openly in `P`, for a
convex interval `J` about zero.  An open set of `Y` that deforms to `D` gives a neighbourhood in
`P` that deforms to the copy of `D`. -/
theorem exists_deformsTo_of_collar {J : Set ℝ} (hJ : Convex ℝ J) (h0J : (0 : ℝ) ∈ J)
    {θ : Y × J → X} (hθ : IsEmbedding θ) {P W : Set X} (hW : IsOpen W)
    (hr : range θ = P ∩ W) {M D : Set Y} (hM : IsOpen M) (hD : DeformsTo M D) :
    ∃ W' : Set X, IsOpen W' ∧ P ∩ W' = θ '' (M ×ˢ univ) ∧
      DeformsTo (P ∩ W') ((fun y => θ (y, ⟨0, h0J⟩)) '' D) := by
  obtain ⟨V, hV, hVM⟩ := hθ.isInducing.isOpen_iff.1
    (show IsOpen (M ×ˢ (univ : Set J)) from hM.prod isOpen_univ)
  have heq : P ∩ (W ∩ V) = θ '' (M ×ˢ univ) := by
    rw [← inter_assoc, ← hr, ← image_preimage_eq_range_inter, hVM]
  refine ⟨W ∩ V, hW.inter hV, heq, ?_⟩
  rw [heq, show (fun y => θ (y, (⟨0, h0J⟩ : J))) '' D = θ '' (D ×ˢ {⟨0, h0J⟩}) by
    rw [prod_singleton, image_image]]
  exact (hD.prod hJ h0J).image hθ

/-- Two closed sets with deformation neighbourhoods of their common part in each have open
neighbourhoods in the union of the same homotopy types, the common part too. -/
theorem exists_cover_union (hA : IsClosed A) (hB : IsClosed B) {W₁ W₂ : Set X}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (h₁ : DeformsTo (A ∩ W₁) (A ∩ B))
    (h₂ : DeformsTo (B ∩ W₂) (A ∩ B)) :
    ∃ U V : Set ↥(A ∪ B), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv U A) ∧ Nonempty (ContinuousMap.HomotopyEquiv V B) ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V) ↥(A ∩ B)) := by
  have hC₁ := h₁.1
  have hC₂ := h₂.1
  have hV : DeformsTo (B ∪ A ∩ W₁) B := by
    have h := DeformsTo.union hB hA (DeformsTo.refl B) h₁ subset_rfl inter_subset_left
      (fun x hx => hx.2) (fun x hx => hC₁ ⟨hx.2, hx.1⟩) fun x hx => ⟨hx.1, hx.2.1, hx.1⟩
    rwa [union_eq_left.2 (inter_subset_right (s := A) (t := B))] at h
  have hU : DeformsTo (A ∪ B ∩ W₂) A := by
    have h := DeformsTo.union hA hB (DeformsTo.refl A) h₂ subset_rfl inter_subset_left
      (fun x hx => hx.2) (fun x hx => hC₂ ⟨hx.1, hx.2⟩) fun x hx => ⟨hx.1, hx.1, hx.2.1⟩
    rwa [union_eq_left.2 (inter_subset_left (s := A) (t := B))] at h
  have hI : DeformsTo (A ∩ W₁ ∪ B ∩ W₂) (A ∩ B) := by
    have h := DeformsTo.union hA hB h₁ h₂ inter_subset_left inter_subset_left
      (fun x hx => hC₁ ⟨hx.2, hx.1.1⟩) (fun x hx => hC₂ ⟨hx.1.1, hx.2⟩)
      fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.1, hx.2.1⟩
    rwa [union_self] at h
  let eV : ↥(Subtype.val ⁻¹' (W₁ ∪ Aᶜ) : Set ↥(A ∪ B)) ≃ₜ ↥(B ∪ A ∩ W₁) :=
    SingularHomology.subspaceHomeomorph _ (union_subset subset_union_right
      (inter_subset_left.trans subset_union_left)) fun x => by
        have := x.2
        have := @hC₁ (x : X)
        simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
        tauto
  let eU : ↥(Subtype.val ⁻¹' (W₂ ∪ Bᶜ) : Set ↥(A ∪ B)) ≃ₜ ↥(A ∪ B ∩ W₂) :=
    SingularHomology.subspaceHomeomorph _ (union_subset subset_union_left
      (inter_subset_left.trans subset_union_right)) fun x => by
        have := x.2
        have := @hC₂ (x : X)
        simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
        tauto
  let eI : ↥((Subtype.val ⁻¹' (W₂ ∪ Bᶜ) : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' (W₁ ∪ Aᶜ)) ≃ₜ
      ↥(A ∩ W₁ ∪ B ∩ W₂) :=
    SingularHomology.subspaceHomeomorph _ (union_subset_union inter_subset_left inter_subset_left)
      fun x => by
        have := x.2
        have := @hC₁ (x : X)
        have := @hC₂ (x : X)
        simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
        tauto
  refine ⟨_, _, (hW₂.union hB.isOpen_compl).preimage continuous_subtype_val,
    (hW₁.union hA.isOpen_compl).preimage continuous_subtype_val,
    eq_univ_of_forall fun x : ↥(A ∪ B) => ?_,
    hU.nonempty_homotopyEquiv.map eU.toHomotopyEquiv.trans,
    hV.nonempty_homotopyEquiv.map eV.toHomotopyEquiv.trans,
    hI.nonempty_homotopyEquiv.map eI.toHomotopyEquiv.trans⟩
  have := x.2
  have := @hC₁ (x : X)
  have := @hC₂ (x : X)
  simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
  tauto

/-- **Inclusion–exclusion for two closed sets** with deformation neighbourhoods of their common
part in each. -/
theorem hasFiniteEuler_union (hA : IsClosed A) (hB : IsClosed B) {W₁ W₂ : Set X}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (h₁ : DeformsTo (A ∩ W₁) (A ∩ B))
    (h₂ : DeformsTo (B ∩ W₂) (A ∩ B)) {a b c : ℤ} (fA : HasFiniteEuler A a)
    (fB : HasFiniteEuler B b) (fC : HasFiniteEuler ↥(A ∩ B) c) :
    HasFiniteEuler ↥(A ∪ B) (a + b - c) := by
  obtain ⟨U, V, hU, hV, hUV, ⟨eU⟩, ⟨eV⟩, ⟨eI⟩⟩ := exists_cover_union hA hB hW₁ hW₂ h₁ h₂
  exact HasFiniteEuler.of_cover hU hV hUV (fA.of_homotopyEquiv eU) (fB.of_homotopyEquiv eV)
    (fC.of_homotopyEquiv eI)

/-- Two closed sets cover, and a neighbourhood in `A` of the common part deforms to it.  Then `B`
has an open neighbourhood of its homotopy type, which meets the rest in the rest of the
neighbourhood. -/
theorem exists_cover_side (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ)
    {W : Set X} (hW : IsOpen W) (h : DeformsTo (A ∩ W) (A ∩ B)) :
    ∃ U : Set X, IsOpen U ∧ U ∪ Bᶜ = univ ∧ Nonempty (ContinuousMap.HomotopyEquiv U B) ∧
      U ∩ Bᶜ = (A ∩ W) \ B := by
  have hsub := h.1
  have hcv : ∀ x, x ∈ A ∨ x ∈ B := fun x => hcov.symm.subset (mem_univ x)
  have hU : DeformsTo (B ∪ A ∩ W) B := by
    have h' := DeformsTo.union hB hA (DeformsTo.refl B) h subset_rfl inter_subset_left
      (fun x hx => hx.2) (fun x hx => hsub ⟨hx.2, hx.1⟩) fun x hx => ⟨hx.1, hx.2.1, hx.1⟩
    rwa [union_eq_left.2 (inter_subset_right (s := A) (t := B))] at h'
  have hUeq : W ∪ Aᶜ = B ∪ A ∩ W := by
    ext x
    have := hcv x
    have := @hsub x
    simp only [mem_union, mem_compl_iff, mem_inter_iff] at *
    tauto
  refine ⟨_, hW.union hA.isOpen_compl, ?_, hUeq ▸ hU.nonempty_homotopyEquiv, ?_⟩
  all_goals
    ext x
    have := hcv x
    have := @hsub x
    simp only [mem_union, mem_compl_iff, mem_inter_iff, Set.mem_sdiff, mem_univ, iff_true] at *
    tauto

end Subsets

end HandleCalculus

end
