/-
Uniqueness of module traces on indecomposable module categories.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.ModuleTrace
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness of module traces

Two module traces differ by a natural automorphism of the identity that commutes with the action.
On an indecomposable finite semisimple module category over an algebraically closed field such an
automorphism is a scalar, so the two traces are proportional.

* `FurtherTheory.ModuleTraceUnique.exists_ratio`: the automorphism relating two traces.
* `FurtherTheory.ModuleTraceUnique.central_eq_smul`: for an indecomposable module category it is
  a scalar.
* `FurtherTheory.ModuleTraceUnique.exists_eq_mul`: the traces are proportional.
-/

universe w v u v' u'

namespace FurtherTheory.ModuleTraceUnique

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Ratio

variable [RightRigidCategory C] [PivotalCategoryB C]

omit [Preadditive M] in
/-- The partial trace commutes with an endomorphism of the object acted on. -/
theorem actionPartialTrace_actionHomRight_comp {X : C} {m : M} (g : m ⟶ m)
    (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    actionPartialTrace (X ⊴ₗ g ≫ f) = g ≫ actionPartialTrace f := by
  simp only [actionPartialTrace, actionHomRight_comp, Category.assoc]
  have h1 : (αₗ (Xᘁ : C) X m).hom ≫ (Xᘁ : C) ⊴ₗ X ⊴ₗ g =
      ((Xᘁ : C) ⊗ X) ⊴ₗ g ≫ (αₗ (Xᘁ : C) X m).hom := by simp
  rw [reassoc_of% h1, ← action_exchange_assoc]
  simp

/-- An endomorphism is determined by the values of a trace on its composites. -/
theorem eq_of_tr_comp_eq (Θ : ModuleTrace k C M) {m n : M} {f g : m ⟶ n}
    (h : ∀ r : n ⟶ m, Θ.tr m (f ≫ r) = Θ.tr m (g ≫ r)) : f = g := by
  refine sub_eq_zero.1 (Θ.nondegenerate _ fun r => ?_)
  rw [Preadditive.sub_comp, map_sub, h, sub_self]

/-- Two module traces differ by a natural automorphism of the identity that commutes with the
action. -/
theorem exists_ratio (hfin : ∀ m : M, Module.Finite k (m ⟶ m)) (Θ Θ' : ModuleTrace k C M) :
    ∃ z : ∀ m : M, m ≅ m, (∀ {m n : M} (f : m ⟶ n), f ≫ (z n).hom = (z m).hom ≫ f) ∧
      (∀ (c : C) (m : M), (z (c ⊙ₗ m)).hom = c ⊴ₗ (z m).hom) ∧
      ∀ (m : M) (f : m ⟶ m), Θ'.tr m f = Θ.tr m ((z m).hom ≫ f) := by
  have hex : ∀ (Φ Ψ : ModuleTrace k C M) (m : M),
      ∃ z : m ⟶ m, ∀ f, Ψ.tr m f = Φ.tr m (z ≫ f) := by
    intro Φ Ψ m
    have := hfin m
    let φ : (m ⟶ m) →ₗ[k] Module.Dual k (m ⟶ m) := (Linear.comp m m m).compr₂ (Φ.tr m)
    have hinj : Function.Injective φ := fun f g h =>
      eq_of_tr_comp_eq Φ fun r => LinearMap.congr_fun h r
    obtain ⟨z, hz⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hinj (Ψ.tr m)
    exact ⟨z, fun f => (LinearMap.congr_fun hz f).symm⟩
  choose z hz using hex Θ Θ'
  choose z' hz' using hex Θ' Θ
  have hnat : ∀ {m n : M} (f : m ⟶ n), f ≫ z n = z m ≫ f := fun {m n} f =>
    eq_of_tr_comp_eq Θ fun r => by
      rw [Category.assoc, Category.assoc, Θ.tr_comm, Category.assoc, ← hz, ← hz, Θ'.tr_comm]
  have hid : ∀ m, z m ≫ z' m = 𝟙 m := fun m => eq_of_tr_comp_eq Θ fun r => by
    rw [Category.id_comp, Category.assoc, ← hz, ← hz']
  refine ⟨fun m => ⟨z m, z' m, hid m, by rw [hnat (z' m)]; exact hid m⟩, hnat, fun c m => ?_, hz⟩
  refine eq_of_tr_comp_eq Θ fun r => ?_
  change Θ.tr _ (z _ ≫ r) = Θ.tr _ (c ⊴ₗ z m ≫ r)
  rw [← hz, Θ'.tr_action, Θ.tr_action, hz, actionPartialTrace_actionHomRight_comp]

end Ratio

variable [IsAlgClosed k] [Preadditive C] [Linear k C] [ActionLinear k C M]

variable (k) in
omit [IsAlgClosed k] in
include k in
/-- Acting commutes with differences. -/
theorem actionHomRight_sub (c : C) {m m' : M} (f g : m ⟶ m') :
    c ⊴ₗ (f - g) = c ⊴ₗ f - c ⊴ₗ g := by
  rw [eq_sub_iff_add_eq, ← ActionLinear.actionHomRight_add (k := k), sub_add_cancel]

/-- On an indecomposable semisimple module category a natural endomorphism of the identity that
commutes with the action is a scalar. -/
theorem central_eq_smul [IsLocallyFinite k M] [IsSemisimple M]
    (h : IsIndecomposableAction C M) (z : ∀ m : M, m ⟶ m)
    (hnat : ∀ {m n : M} (f : m ⟶ n), f ≫ z n = z m ≫ f)
    (hact : ∀ (c : C) (m : M), z (c ⊙ₗ m) = c ⊴ₗ z m) :
    ∃ r : k, ∀ m, z m = r • 𝟙 m := by
  classical
  have hfin : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨A, hA⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst hA
  -- the point where an eigenvalue is read off
  obtain ⟨m₀, hm₀⟩ := h.1
  obtain ⟨n₀, T₀, b₀, hT₀, ⟨hb₀⟩, ⟨e₀⟩⟩ := exists_bicone_simple k m₀
  have hne : Nonempty (Fin n₀) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    apply hm₀
    refine ((IsZero.iff_id_eq_zero b₀.pt).2 ?_).of_iso e₀
    rw [← IsBilimit.total hb₀, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨i₀⟩ := hne
  have := hT₀ i₀
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (z (T₀ i₀))
  let P : ObjectProperty M := fun m => z m = c • 𝟙 m
  let Q : ObjectProperty M := fun m => ∃ w : m ⟶ m, z m ≫ w - c • w = 𝟙 m
  have hP : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m) := fun X m (hm : z m = c • 𝟙 m) => by
    change z _ = _
    rw [hact, hm, ActionLinear.actionHomRight_smul, actionHomRight_id]
  have hQ : ∀ (X : C) (m : M), Q m → Q (X ⊙ₗ m) := fun X m ⟨w, hw⟩ => ⟨X ⊴ₗ w, by
    rw [hact, ← actionHomRight_comp, ← ActionLinear.actionHomRight_smul,
      ← actionHomRight_sub k, hw, actionHomRight_id]⟩
  have hPQ : ∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0 := by
    intro p q (hp : z p = c • 𝟙 p) ⟨w, hw⟩ f
    rw [← Category.comp_id f, ← hw, Preadditive.comp_sub, reassoc_of% (hnat f), hp]
    simp
  have hQP : ∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0 := by
    intro p q (hp : z p = c • 𝟙 p) ⟨w, hw⟩ f
    rw [← Category.id_comp f, ← hw, Preadditive.sub_comp, ← hnat w, Category.assoc, ← hnat f, hp]
    simp
  have hdec : ∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt) := by
    intro m
    obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k m
    have hex : ∀ i, ∃ r : k, r • 𝟙 (T i) = z (T i) := fun i =>
      haveI := hT i
      endomorphism_simple_eq_smul_id k _
    choose r hr using hex
    let π : ∀ i, m ⟶ T i := fun i => e.hom ≫ b.π i
    let ι : ∀ i, T i ⟶ m := fun i => b.ι i ≫ e.inv
    have hcross : ∀ i j, i ≠ j → (π i ≫ ι i) ≫ π j ≫ ι j = 0 := fun i j hij => by
      simp [π, ι, reassoc_of% (bicone_ι_π_ne b hij)]
    have htot : ∑ i, π i ≫ ι i = 𝟙 m := by
      have ht := congrArg (fun t => e.hom ≫ t ≫ e.inv) (IsBilimit.total hb)
      simpa [π, ι, Preadditive.comp_sum, Preadditive.sum_comp] using ht
    have hz : ∀ i, z m ≫ π i ≫ ι i = r i • (π i ≫ ι i) := fun i => by
      rw [← reassoc_of% (hnat (π i)), ← hr]
      simp
    let s : Finset (Fin n) := Finset.univ.filter fun i => r i = c
    let a : m ⟶ m := ∑ i ∈ s, π i ≫ ι i
    let a' : m ⟶ m := ∑ i ∈ sᶜ, π i ≫ ι i
    let w : m ⟶ m := ∑ i ∈ sᶜ, (r i - c)⁻¹ • (π i ≫ ι i)
    have hsum : a + a' = 𝟙 m := (Finset.sum_add_sum_compl s _).trans htot
    have haa' : a ≫ a' = 0 := by
      simp only [a, a', Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi =>
        hcross i j fun hij => Finset.mem_compl.1 hj (hij ▸ hi)
    have ha'a : a' ≫ a = 0 := by
      simp only [a, a', Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi =>
        hcross i j fun hij => Finset.mem_compl.1 hi (hij ▸ hj)
    have haa : a ≫ a = a := by
      have := congrArg (a ≫ ·) hsum
      simpa [haa'] using this
    have ha'a' : a' ≫ a' = a' := by
      have := congrArg (a' ≫ ·) hsum
      simpa [ha'a] using this
    have hza : z m ≫ a = c • a := by
      simp only [a, Preadditive.comp_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hz, (Finset.mem_filter.1 hi).2]
    have hzw : z m ≫ w - c • w = a' := by
      simp only [w, a', Preadditive.comp_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : r i - c ≠ 0 := sub_ne_zero.2 fun h' => Finset.mem_compl.1 hi (by simp [s, h'])
      rw [Linear.comp_smul, hz, smul_smul, smul_smul, ← sub_smul]
      rw [mul_comm c, ← mul_sub, inv_mul_cancel₀ hi', one_smul]
    obtain ⟨p, ip, rp, hip, hrp⟩ := IsIdempotentComplete.idempotents_split m a haa
    obtain ⟨q, iq, rq, hiq, hrq⟩ := IsIdempotentComplete.idempotents_split m a' ha'a'
    have hpa : ip ≫ a = ip := by rw [← hrp, reassoc_of% hip]
    have har : a ≫ rp = rp := by rw [← hrp, Category.assoc, hip, Category.comp_id]
    have hqa : iq ≫ a' = iq := by rw [← hrq, reassoc_of% hiq]
    have har' : a' ≫ rq = rq := by rw [← hrq, Category.assoc, hiq, Category.comp_id]
    have h12 : ip ≫ rq = 0 := by
      rw [← hpa, ← har', Category.assoc, ← Category.assoc a, haa', zero_comp, comp_zero]
    have h21 : iq ≫ rp = 0 := by
      rw [← hqa, ← har, Category.assoc, ← Category.assoc a', ha'a, zero_comp, comp_zero]
    let bb : BinaryBicone p q :=
      { pt := m
        fst := rp
        snd := rq
        inl := ip
        inr := iq
        inl_fst := hip
        inl_snd := h12
        inr_fst := h21
        inr_snd := hiq }
    refine ⟨p, q, bb, ?_, ⟨iq ≫ w ≫ rq, ?_⟩,
      ⟨isBinaryBilimitOfTotal bb (by simp only [bb, hrp, hrq, hsum])⟩, ⟨Iso.refl _⟩⟩
    · change z p = c • 𝟙 p
      have hzr : z m ≫ rp = c • rp := by
        rw [← har, reassoc_of% hza, Linear.smul_comp, har]
      calc z p = z p ≫ ip ≫ rp := by rw [hip, Category.comp_id]
        _ = ip ≫ z m ≫ rp := by rw [← reassoc_of% (hnat ip)]
        _ = c • 𝟙 p := by rw [hzr, Linear.comp_smul, hip]
    · rw [← reassoc_of% (hnat iq), ← Linear.comp_smul, ← Preadditive.comp_sub,
        ← Category.assoc (z m), ← Linear.smul_comp, ← Preadditive.sub_comp, hzw, ← Category.assoc,
        hqa, hiq]
  rcases h.2 P Q hP hQ hdec hPQ hQP with hp | hq
  · exact absurd (hp _ hc.symm) (fun hz => id_nonzero (T₀ i₀) (hz.eq_of_src _ _))
  · refine ⟨c, fun m => ?_⟩
    obtain ⟨p, q, b, hp, hq', ⟨hb⟩, ⟨e⟩⟩ := hdec m
    have hone : e.hom ≫ b.fst ≫ b.inl ≫ e.inv = 𝟙 m := by
      have ht := IsBilimit.binary_total hb
      rw [(hq q hq').eq_of_tgt b.snd 0, zero_comp, add_zero] at ht
      rw [reassoc_of% ht, Iso.hom_inv_id]
    have hp' : z p = c • 𝟙 p := hp
    calc z m = z m ≫ e.hom ≫ b.fst ≫ b.inl ≫ e.inv := by rw [hone, Category.comp_id]
      _ = (e.hom ≫ b.fst) ≫ z p ≫ b.inl ≫ e.inv := by
        simp only [← Category.assoc, hnat (e.hom ≫ b.fst)]
      _ = c • 𝟙 m := by rw [hp', Linear.smul_comp, Category.id_comp, Linear.comp_smul,
          Category.assoc, hone]

/-- Two module traces on an indecomposable semisimple module category over an algebraically
closed field are proportional, with a nonzero factor. -/
theorem exists_eq_mul [RightRigidCategory C] [PivotalCategoryB C] [IsLocallyFinite k M]
    [IsSemisimple M] (h : IsIndecomposableModuleCategory C M) (Θ Θ' : ModuleTrace k C M) :
    ∃ r : k, r ≠ 0 ∧ ∀ (m : M) (f : m ⟶ m), Θ'.tr m f = r * Θ.tr m f := by
  have hb : HasBinaryBiproducts M := by
    obtain ⟨A, hA⟩ := IsLocallyFinite.abelian (k := k) (C := M)
    subst hA
    infer_instance
  have hfin : ∀ m n : M, Module.Finite k (m ⟶ n) := IsLocallyFinite.finite_hom
  obtain ⟨z, hnat, hact, hz⟩ := exists_ratio (fun m => hfin m m) Θ Θ'
  obtain ⟨r, hr⟩ := central_eq_smul (k := k)
    (isIndecomposableAction_of_isIndecomposableModuleCategory k h) (fun m => (z m).hom) hnat hact
  have hval : ∀ (m : M) (f : m ⟶ m), Θ'.tr m f = r * Θ.tr m f := fun m f => by
    rw [hz, hr, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul]
  refine ⟨r, fun h0 => h.1 fun m => (IsZero.iff_id_eq_zero m).2 ?_, hval⟩
  exact Θ'.nondegenerate _ fun g => by rw [hval, h0, zero_mul]

end FurtherTheory.ModuleTraceUnique
