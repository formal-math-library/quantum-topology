/-
Traces of the diagonal blocks of an endomorphism of a decomposed space.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of diagonal blocks

For an independent spanning family of subspaces the trace of a diagonal block is additive in short
exact sequences compatible with the families and multiplicative on tensor products.

## Main statements

* `GarsideBaxter.Transfer.blockTrace_add_of_exact`.
* `GarsideBaxter.Transfer.blockTrace_tensor`.
-/

open Module TensorProduct QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

variable {ι κ τ : Type*} {V V' V'' M N T : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V'']
  [Module ℂ V''] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup T]
  [Module ℂ T]

/-- The trace of the block of an endomorphism at a member of a family of subspaces. -/
noncomputable def blockTrace (p : ι → Submodule ℂ V) (i : ι) : End ℂ V →ₗ[ℂ] ℂ where
  toFun f := LinearMap.trace ℂ (p i) (componentProjection p i ∘ₗ f ∘ₗ (p i).subtype)
  map_add' f g := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c f := by simp [LinearMap.comp_smul, LinearMap.smul_comp]

/-- Linear maps that agree on the members of a spanning family are equal. -/
theorem ext_of_iSup_eq_top {p : ι → Submodule ℂ V} (htop : ⨆ i, p i = ⊤) {f g : V →ₗ[ℂ] V'}
    (h : ∀ i, ∀ w ∈ p i, f w = g w) : f = g :=
  LinearMap.ext fun _ => (iSup_le fun i w hw => LinearMap.mem_eqLocus.2 (h i w hw) :
    (⨆ i, p i) ≤ LinearMap.eqLocus f g) (htop ▸ Submodule.mem_top)

/-- An endomorphism that sends a member of the family to another one has no trace there. -/
theorem blockTrace_eq_zero {p : ι → Submodule ℂ V} (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤)
    {i j : ι} (hij : j ≠ i) {f : End ℂ V} (hf : ∀ v ∈ p i, f v ∈ p j) : blockTrace p i f = 0 := by
  have h : componentProjection p i ∘ₗ f ∘ₗ (p i).subtype = 0 :=
    LinearMap.ext fun v => componentProjection_apply_of_ne hind htop hij (hf v v.2)
  exact (congrArg (LinearMap.trace ℂ (p i)) h).trans (map_zero _)

/-- An endomorphism that acts as a scalar on a member of the family. -/
theorem blockTrace_of_smul {p : ι → Submodule ℂ V} (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤)
    {i : ι} [Module.Finite ℂ (p i)] {c : ℂ} {f : End ℂ V} (hf : ∀ v ∈ p i, f v = c • v) :
    blockTrace p i f = c * finrank ℂ (p i) := by
  have h : componentProjection p i ∘ₗ f ∘ₗ (p i).subtype = c • LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, hf v v.2, map_smul, Submodule.coe_smul,
        componentProjection_apply_of_mem hind htop v.2])
  rw [show blockTrace p i f = LinearMap.trace ℂ (p i) (c • LinearMap.id) from
    congrArg (LinearMap.trace ℂ (p i)) h, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- A map that respects two families commutes with their projections. -/
theorem componentProjection_comm {p' : ι → Submodule ℂ V'} {p : ι → Submodule ℂ V}
    (hind' : iSupIndep p') (htop' : ⨆ i, p' i = ⊤) (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤)
    {f : V' →ₗ[ℂ] V} (hf : ∀ i, ∀ v ∈ p' i, f v ∈ p i) (i : ι) (v : V') :
    (componentProjection p i (f v) : V) = f (componentProjection p' i v) := by
  refine LinearMap.congr_fun (f := (p i).subtype ∘ₗ componentProjection p i ∘ₗ f)
    (g := f ∘ₗ (p' i).subtype ∘ₗ componentProjection p' i)
    (ext_of_iSup_eq_top htop' fun j w hw => ?_) v
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rcases eq_or_ne j i with rfl | h
  · rw [componentProjection_apply_of_mem hind htop (hf j w hw),
      componentProjection_apply_of_mem hind' htop' hw]
  · rw [componentProjection_apply_of_ne hind htop h (hf j w hw),
      componentProjection_apply_of_ne hind' htop' h hw, Submodule.coe_zero, Submodule.coe_zero,
      map_zero]

/-- **Additivity in short exact sequences.** -/
theorem blockTrace_add_of_exact {p' : ι → Submodule ℂ V'} {p : ι → Submodule ℂ V}
    {p'' : ι → Submodule ℂ V''} (hind' : iSupIndep p') (htop' : ⨆ i, p' i = ⊤) (hind : iSupIndep p)
    (htop : ⨆ i, p i = ⊤) (hind'' : iSupIndep p'') (htop'' : ⨆ i, p'' i = ⊤)
    {f : V' →ₗ[ℂ] V} {g : V →ₗ[ℂ] V''} (hf : Function.Injective f)
    (hex : ∀ v, g v = 0 ↔ v ∈ LinearMap.range f) (hmem : ∀ i, ∀ v ∈ p' i, f v ∈ p i) (i : ι)
    (hg : (p i).map g = p'' i) (hmemg : ∀ j, ∀ v ∈ p j, g v ∈ p'' j)
    [Module.Finite ℂ (p i)] {F' : End ℂ V'} {F : End ℂ V} {F'' : End ℂ V''}
    (h' : ∀ v, F (f v) = f (F' v)) (h'' : ∀ v, g (F v) = F'' (g v)) :
    blockTrace p i F = blockTrace p' i F' + blockTrace p'' i F'' := by
  let a : p' i →ₗ[ℂ] p i := f.restrict (hmem i)
  let b : p i →ₗ[ℂ] p'' i := g.restrict (hmemg i)
  have hbsurj : Function.Surjective b := fun w => by
    obtain ⟨v, hv, hvw⟩ := (hg.symm.le w.2 : (w : V'') ∈ (p i).map g)
    exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩
  have hainj : Function.Injective a := fun v w h => Subtype.ext (hf (congrArg Subtype.val h))
  have hba : ∀ v, b v = 0 → v ∈ LinearMap.range a := fun v hv => by
    obtain ⟨u, hu⟩ := (hex v).1 (congrArg Subtype.val hv)
    refine ⟨componentProjection p' i u, Subtype.ext ?_⟩
    change f (componentProjection p' i u : V') = v
    rw [← componentProjection_comm hind' htop' hind htop hmem, hu,
      componentProjection_apply_of_mem hind htop v.2]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective a (LinearMap.ker_eq_bot.2 hainj)
  obtain ⟨s₀, hs₀⟩ := LinearMap.exists_rightInverse_of_surjective b
    (LinearMap.range_eq_top.2 hbsurj)
  let s : p'' i →ₗ[ℂ] p i := s₀ - a ∘ₗ r ∘ₗ s₀
  have hr' : ∀ v, r (a v) = v := LinearMap.congr_fun hr
  have hba' : ∀ v, b (a v) = 0 := fun v => Subtype.ext ((hex _).2 ⟨v, rfl⟩)
  have hs : b ∘ₗ s = LinearMap.id := LinearMap.ext fun v => by
    simp only [s, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hba', sub_zero]
    exact LinearMap.congr_fun hs₀ v
  have hid : LinearMap.id = a ∘ₗ r + s ∘ₗ b := LinearMap.ext fun v => by
    obtain ⟨u, hu⟩ := hba (v - s (b v)) (by
      rw [map_sub, show b (s (b v)) = b v from LinearMap.congr_fun hs (b v), sub_self])
    have hrs : ∀ w, r (s w) = 0 := fun w => by
      simp only [s, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hr', sub_self]
    have : r v = u := by rw [← hr' u, hu, map_sub, hrs, sub_zero]
    simp only [LinearMap.id_coe, id_eq, LinearMap.add_apply, LinearMap.comp_apply, this, hu,
      sub_add_cancel]
  set c := componentProjection p i ∘ₗ F ∘ₗ (p i).subtype
  have hca : c ∘ₗ a = a ∘ₗ (componentProjection p' i ∘ₗ F' ∘ₗ (p' i).subtype) :=
    LinearMap.ext fun v => Subtype.ext (by
      change (componentProjection p i (F (f v)) : V) = _
      rw [h', componentProjection_comm hind' htop' hind htop hmem]
      rfl)
  have hbc : b ∘ₗ c = (componentProjection p'' i ∘ₗ F'' ∘ₗ (p'' i).subtype) ∘ₗ b :=
    LinearMap.ext fun v => Subtype.ext (by
      change g (componentProjection p i (F v) : V) = _
      rw [← componentProjection_comm hind htop hind'' htop'' hmemg, h'']
      rfl)
  have : Module.Finite ℂ (p'' i) := Module.Finite.of_surjective b hbsurj
  have : Module.Finite ℂ (p' i) := FiniteDimensional.of_injective a hainj
  calc blockTrace p i F = LinearMap.trace ℂ _ (c ∘ₗ (a ∘ₗ r + s ∘ₗ b)) := by
        rw [← hid, LinearMap.comp_id]; rfl
    _ = LinearMap.trace ℂ _ (r ∘ₗ c ∘ₗ a) + LinearMap.trace ℂ _ (b ∘ₗ c ∘ₗ s) := by
        rw [LinearMap.comp_add, map_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
          LinearMap.trace_comp_comm' r (c ∘ₗ a), LinearMap.trace_comp_comm' b (c ∘ₗ s)]
    _ = _ := by
        rw [hca, show r ∘ₗ a ∘ₗ (componentProjection p' i ∘ₗ F' ∘ₗ (p' i).subtype) =
            componentProjection p' i ∘ₗ F' ∘ₗ (p' i).subtype from LinearMap.ext fun v => hr' _,
          show b ∘ₗ c ∘ₗ s = componentProjection p'' i ∘ₗ F'' ∘ₗ (p'' i).subtype from
            LinearMap.ext fun v => (LinearMap.congr_fun hbc (s v)).trans
              (congrArg (componentProjection p'' i ∘ₗ F'' ∘ₗ (p'' i).subtype)
                (LinearMap.congr_fun hs v))]
        rfl

/-- **The trace of a block is multiplicative on tensor products.** -/
theorem blockTrace_tensor {A : ι → Submodule ℂ M} {B : κ → Submodule ℂ N} {G : τ → Submodule ℂ T}
    (hA : iSupIndep A) (hA' : ⨆ i, A i = ⊤) (hB : iSupIndep B) (hB' : ⨆ j, B j = ⊤)
    (hG : iSupIndep G) (hG' : ⨆ t, G t = ⊤) (φ : M ⊗[ℂ] N ≃ₗ[ℂ] T) (mul : ι → κ → τ)
    (hmul : ∀ i j, ∀ a ∈ A i, ∀ b ∈ B j, φ (a ⊗ₜ b) ∈ G (mul i j)) (ν : τ) (S : Finset (ι × κ))
    (hS : ∀ p ∈ S, mul p.1 p.2 = ν)
    (hS' : ∀ i j, mul i j = ν → A i ≠ ⊥ → B j ≠ ⊥ → (i, j) ∈ S)
    [Module.Finite ℂ (G ν)] (hfin : ∀ p ∈ S, Module.Finite ℂ (A p.1) ∧ Module.Finite ℂ (B p.2))
    (f : End ℂ M) (g : End ℂ N) :
    blockTrace G ν (φ.conj (TensorProduct.map f g)) =
      ∑ p ∈ S, blockTrace A p.1 f * blockTrace B p.2 g := by
  classical
  let r : ∀ p : ι × κ, G ν →ₗ[ℂ] A p.1 ⊗[ℂ] B p.2 := fun p =>
    TensorProduct.map (componentProjection A p.1) (componentProjection B p.2) ∘ₗ
      φ.symm.toLinearMap ∘ₗ (G ν).subtype
  let j : ∀ p : ι × κ, A p.1 ⊗[ℂ] B p.2 →ₗ[ℂ] G ν := fun p =>
    componentProjection G ν ∘ₗ φ.toLinearMap ∘ₗ TensorProduct.mapIncl (A p.1) (B p.2)
  have hjval : ∀ p ∈ S, ∀ z, (j p z : T) = φ (TensorProduct.mapIncl (A p.1) (B p.2) z) := by
    intro p hp z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [j, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.mapIncl, Submodule.subtype_apply]
      exact componentProjection_apply_of_mem hG hG' (hS p hp ▸ hmul _ _ _ a.2 _ b.2)
    | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]
  have hid : ∑ p ∈ S, j p ∘ₗ r p = LinearMap.id := by
    let E : M ⊗[ℂ] N →ₗ[ℂ] T := ∑ p ∈ S, φ.toLinearMap ∘ₗ
      TensorProduct.map ((A p.1).subtype ∘ₗ componentProjection A p.1)
        ((B p.2).subtype ∘ₗ componentProjection B p.2)
    have hE : E = (G ν).subtype ∘ₗ componentProjection G ν ∘ₗ φ.toLinearMap := by
      refine TensorProduct.ext (ext_of_iSup_eq_top hA' fun i a ha => ext_of_iSup_eq_top hB'
        fun k b hb => ?_)
      simp only [E, TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, Submodule.subtype_apply]
      by_cases hne : a = 0 ∨ b = 0
      · rcases hne with rfl | rfl <;> simp
      push Not at hne
      by_cases hν : mul i k = ν
      · rw [componentProjection_apply_of_mem hG hG' (hν ▸ hmul i k a ha b hb),
          Finset.sum_eq_single (i, k) (fun p _ hp => ?_) fun h => absurd (hS' i k hν
            (fun h0 => hne.1 ((Submodule.mem_bot ℂ).1 (h0 ▸ ha)))
            fun h0 => hne.2 ((Submodule.mem_bot ℂ).1 (h0 ▸ hb))) h,
          componentProjection_apply_of_mem hA hA' ha, componentProjection_apply_of_mem hB hB' hb]
        by_cases h1 : i = p.1
        · rw [componentProjection_apply_of_ne hB hB' (fun h2 => hp (Prod.ext h1.symm h2.symm)) hb]
          simp
        · rw [componentProjection_apply_of_ne hA hA' h1 ha]
          simp
      · rw [componentProjection_apply_of_ne hG hG' hν (hmul i k a ha b hb)]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h1 : i = p.1
        · rw [componentProjection_apply_of_ne hB hB' (fun h2 => hν (by rw [h1, h2, hS p hp])) hb]
          simp
        · rw [componentProjection_apply_of_ne hA hA' h1 ha]
          simp
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.id_coe, id_eq]
    have := LinearMap.congr_fun hE (φ.symm x)
    simp only [E, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Submodule.subtype_apply,
      componentProjection_apply_of_mem hG hG' x.2] at this
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) this
    rw [LinearMap.comp_apply, hjval p hp]
    simp only [r, LinearMap.comp_apply, TensorProduct.mapIncl, TensorProduct.map_map,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
  set c := componentProjection G ν ∘ₗ φ.conj (TensorProduct.map f g) ∘ₗ (G ν).subtype with hc
  change LinearMap.trace ℂ _ c = _
  have hsum : c = ∑ p ∈ S, c ∘ₗ j p ∘ₗ r p := LinearMap.ext fun x => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum]
    exact congrArg c (by simpa using (LinearMap.congr_fun hid x).symm)
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_, _⟩ := hfin p hp
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' (r p) (c ∘ₗ j p)]
  have hrG : ∀ x : T, r p (componentProjection G ν x) =
      TensorProduct.map (componentProjection A p.1) (componentProjection B p.2) (φ.symm x) := by
    intro x
    obtain ⟨z, rfl⟩ := φ.surjective x
    rw [LinearEquiv.symm_apply_apply]
    refine LinearMap.congr_fun (f := r p ∘ₗ componentProjection G ν ∘ₗ φ.toLinearMap)
      (g := TensorProduct.map (componentProjection A p.1) (componentProjection B p.2))
      (TensorProduct.ext (ext_of_iSup_eq_top hA' fun i a ha => ext_of_iSup_eq_top hB'
        fun k b hb => ?_)) z
    simp only [TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul]
    by_cases hν : mul i k = ν
    · simp only [r, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
        componentProjection_apply_of_mem hG hG' (hν ▸ hmul i k a ha b hb),
        LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
    · rw [componentProjection_apply_of_ne hG hG' hν (hmul i k a ha b hb), map_zero]
      by_cases h1 : i = p.1
      · rw [componentProjection_apply_of_ne hB hB' (fun h2 => hν (by rw [h1, h2, hS p hp])) hb,
          tmul_zero]
      · rw [componentProjection_apply_of_ne hA hA' h1 ha, zero_tmul]
  have hblock : r p ∘ₗ c ∘ₗ j p =
      TensorProduct.map (componentProjection A p.1 ∘ₗ f ∘ₗ (A p.1).subtype)
        (componentProjection B p.2 ∘ₗ g ∘ₗ (B p.2).subtype) := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hc]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, hjval p hp, LinearEquiv.conj_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.mapIncl,
      TensorProduct.map_map, LinearMap.comp_assoc]
    refine (hrG _).trans ?_
    rw [LinearEquiv.symm_apply_apply, TensorProduct.map_map]
  rw [hblock, LinearMap.trace_tensorProduct']
  rfl

end GarsideBaxter.Transfer
