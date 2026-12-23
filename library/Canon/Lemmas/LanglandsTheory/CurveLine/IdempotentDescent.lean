import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.OfInjective
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# An idempotent module which is free of rank one on a flat covering

Along a family of flat maps with jointly surjective spectra membership in submodules, bijectivity
of linear maps and, for a finite family, finite generation descend.  So a module with a
multiplication `L × L → L` whose values span, which becomes free of rank one on such a finite
covering, is free of rank one: the units of the covering are the images of one unit.

## Main results

* `LanglandsTheory.mem_of_forall_mem_span`
* `LanglandsTheory.bijective_of_forall_baseChange`
* `LanglandsTheory.finite_of_forall_baseChange`
* `LanglandsTheory.exists_bijective_smul_of_baseChange`
-/

open TensorProduct

namespace LanglandsTheory

/-- Componentwise base change of a finite power is a base change. -/
theorem isSemilinearBaseChange_compLeft {R S M N σ : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Fintype σ]
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (G : (σ → M) →ₛₗ[φ] (σ → N))
    (hG : ∀ v i, G v i = g (v i)) : G.IsSemilinearBaseChange := by
  classical
  let := φ.toAlgebra
  let e := TensorProduct.piRight R S S fun _ : σ => M
  refine (LinearMap.isSemilinearBaseChange_iff G).2 ?_
  have key : ∀ z, G.tensorLift z = fun i => g.tensorLift (e z i) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => funext i; simp
    | tmul s v => funext i; simp [LinearMap.tensorLift_tmul, hG, e]
    | add a b ha hb => funext i; simp [map_add, ha, hb]
  have h : ⇑G.tensorLift = (fun w : σ → S ⊗[R] M => fun i => g.tensorLift (w i)) ∘ e := funext key
  rw [h]
  exact (Function.Bijective.piMap fun _ => (LinearMap.isSemilinearBaseChange_iff g).1 hg).comp
    e.bijective

/-- A map of rings is the base change of the ring. -/
theorem isSemilinearBaseChange_toSemilinearMap {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : φ.toSemilinearMap.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  refine (LinearMap.isSemilinearBaseChange_iff _).2 ?_
  have h : ⇑φ.toSemilinearMap.tensorLift = TensorProduct.rid R S := funext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s r =>
      rw [LinearMap.tensorLift_tmul, TensorProduct.rid_tmul]
      show s * φ r = φ r * s
      exact mul_comm s (φ r)
    | add a b ha hb => simp [map_add, ha, hb]
  rw [h]
  exact (TensorProduct.rid R S).bijective

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L] {ι : Type*} {B N : ι → Type*}
  [∀ i, CommRing (B i)] {φ : ∀ i, A →+* B i} [∀ i, AddCommGroup (N i)]
  [∀ i, Module (B i) (N i)] {g : ∀ i, L →ₛₗ[φ i] N i} (hg : ∀ i, (g i).IsSemilinearBaseChange)
  (hφ : ∀ i, (φ i).Flat)
  (hcover : ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (φ i)))

include hg hφ hcover in
/-- **Membership in a submodule descends along a flat covering.** -/
theorem mem_of_forall_mem_span {P : Submodule A L} {x : L}
    (hx : ∀ i, g i x ∈ Submodule.span (B i) (g i '' P)) : x ∈ P := by
  rw [← P.ker_mkQ, LinearMap.mem_ker]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal
    (LinearMap.ker (LinearMap.toSpanSingleton A _ (P.mkQ x))) fun htop => hne (by
      have := (Ideal.eq_top_iff_one _).1 htop
      rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this)
  obtain ⟨i, q, hq⟩ := hcover ⟨m, hm.isPrime⟩
  let := (φ i).toAlgebra
  let one : (L ⧸ P) →ₛₗ[φ i] B i ⊗[A] (L ⧸ P) :=
    { toFun := fun z => 1 ⊗ₜ[A] z
      map_add' := fun a b => tmul_add _ a b
      map_smul' := fun r z => by
        rw [tmul_smul, algebra_compatible_smul (B i) r, RingHom.algebraMap_toAlgebra] }
  have hone : one.IsSemilinearBaseChange := by
    refine (LinearMap.isSemilinearBaseChange_iff one).2 ?_
    have h : ⇑one.tensorLift = id := funext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s m => simp [LinearMap.tensorLift_tmul, one, smul_tmul']
      | add a b ha hb => simp_all [map_add]
    rw [h]
    exact Function.bijective_id
  obtain ⟨F, hF⟩ := (hg i).exists_extend (σ := RingHom.id (B i))
    (one.toAddMonoidHom.comp P.mkQ.toAddMonoidHom) fun r z => by
      show one (P.mkQ (r • z)) = φ i r • one (P.mkQ z)
      rw [map_smul, LinearMap.map_smulₛₗ]
  have h₀ : one (P.mkQ x) = 0 := by
    refine (hF x).symm.trans ?_
    refine (Submodule.span_le (p := LinearMap.ker F)).2 ?_ (hx i)
    rintro _ ⟨z, hz, rfl⟩
    show F (g i z) = 0
    rw [hF]
    show one (P.mkQ z) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).2 hz, map_zero]
  have htop := hone.map_eq_top (hφ i) h₀
  refine q.isPrime.ne_top (top_le_iff.1 (htop.symm.le.trans (Ideal.map_le_iff_le_comap.2 ?_)))
  exact hle.trans (congrArg PrimeSpectrum.asIdeal hq).ge

include hg hφ hcover in
/-- **Bijectivity of a linear map descends along a flat covering.** -/
theorem bijective_of_forall_baseChange {L' : Type*} [AddCommGroup L'] [Module A L']
    {N' : ι → Type*} [∀ i, AddCommGroup (N' i)] [∀ i, Module (B i) (N' i)]
    {g' : ∀ i, L' →ₛₗ[φ i] N' i} (hg' : ∀ i, (g' i).IsSemilinearBaseChange) (f : L →ₗ[A] L')
    (f' : ∀ i, N i →ₗ[B i] N' i) (hf : ∀ i x, f' i (g i x) = g' i (f x))
    (h : ∀ i, Function.Bijective (f' i)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => (Submodule.mem_bot A).1
    (mem_of_forall_mem_span hg hφ hcover fun i => ?_), fun y => ?_⟩
  · rw [(injective_iff_map_eq_zero (f' i)).1 (h i).1 (g i x) (by rw [hf, hx, map_zero])]
    exact zero_mem _
  · refine LinearMap.mem_range.1 (mem_of_forall_mem_span hg' hφ hcover fun i => ?_)
    obtain ⟨n, hn⟩ := (h i).2 (g' i y)
    rw [← hn]
    refine (hg i).induction (p := fun n => f' i n ∈ Submodule.span (B i)
      (g' i '' (LinearMap.range f : Set L'))) n ?_ ?_ ?_
    · rw [map_zero]; exact zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro s z
      rw [map_smul, hf]
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨_, ⟨z, rfl⟩, rfl⟩)

include hg hφ hcover in
/-- **Finite generation descends along a finite flat covering.** -/
theorem finite_of_forall_baseChange [Finite ι] [∀ i, Module.Finite (B i) (N i)] :
    Module.Finite A L := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hS : ∀ i, ∃ S : Finset L, Submodule.span (B i) (g i '' S) = ⊤ := fun i => by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := B i) (M := N i)
    have hspan : ∀ t : N i, t ∈ Submodule.span (B i) (Set.range (g i)) := fun n =>
      (hg i).induction (p := fun n => n ∈ Submodule.span (B i) _) n (zero_mem _)
        (fun _ _ ha hb => add_mem ha hb)
        fun s z => Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self z))
    choose c hc using fun t : N i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan t)
    refine ⟨T.biUnion fun t => (c t).support, eq_top_iff.2 (hT.ge.trans (Submodule.span_le.2 ?_))⟩
    intro t ht
    rw [← hc t]
    exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨z, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, hz⟩), rfl⟩)
  choose S hS using hS
  refine ⟨⟨Finset.univ.biUnion S, eq_top_iff.2 fun x _ =>
    mem_of_forall_mem_span hg hφ hcover fun i => ?_⟩⟩
  refine Submodule.span_mono (Set.image_mono ?_) ((hS i).symm ▸ Submodule.mem_top)
  exact fun z hz => Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩))

include hg hφ hcover in
/-- **A module with a spanning multiplication that is free of rank one on a finite flat covering is
free of rank one.** -/
theorem exists_bijective_smul_of_baseChange [Finite ι] {μ : L →ₗ[A] L →ₗ[A] L}
    (hμ : Submodule.span A {z | ∃ x y, μ x y = z} = ⊤)
    (he : ∀ i, ∃ e : N i, Function.Bijective fun b : B i => b • e) :
    ∃ c : L, Function.Bijective fun a : A => a • c := by
  classical
  choose e he using he
  let E := fun i => LinearEquiv.ofBijective (LinearMap.toSpanSingleton (B i) (N i) (e i)) (he i)
  -- the coordinate
  let χ : ∀ i, L →ₛₗ[φ i] B i := fun i => (E i).symm.toLinearMap.comp (g i)
  have hχ : ∀ i x, χ i x • e i = g i x := fun i x => (E i).apply_symm_apply (g i x)
  have hext : ∀ i (h : L →ₛₗ[φ i] B i), ∃ t, ∀ x, h x = χ i x * t := fun i h => by
    obtain ⟨F, hF⟩ := (hg i).exists_extend (σ := RingHom.id (B i)) h.toAddMonoidHom
      fun r x => h.map_smulₛₗ r x
    refine ⟨F (e i), fun x => ?_⟩
    exact (hF x).symm.trans (((congrArg F (hχ i x)).symm.trans (map_smul F _ _)).trans rfl)
  have hone : ∀ i, Submodule.span (B i) (Set.range (χ i)) = ⊤ := fun i => eq_top_iff.2 fun b _ => by
    have hmem : ∀ n, (E i).symm n ∈ Submodule.span (B i) (Set.range (χ i)) := fun n =>
      (hg i).induction (p := fun n => (E i).symm n ∈ Submodule.span (B i) _) n
        (by rw [map_zero]; exact zero_mem _)
        (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
        fun s z => by
          rw [map_smul]
          exact Submodule.smul_mem _ s (Submodule.subset_span ⟨z, rfl⟩)
    simpa using hmem (E i b)
  have hcancel : ∀ i (t t' : B i), (∀ x, χ i x * t = χ i x * t') → t = t' := fun i t t' h => by
    have h₁ : (LinearMap.mulRight (B i) (t - t')) 1 = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker _)).2 ?_
        ((hone i).symm ▸ Submodule.mem_top : (1 : B i) ∈ Submodule.span (B i) (Set.range (χ i)))
      rintro _ ⟨x, rfl⟩
      show χ i x * (t - t') = 0
      rw [mul_sub, h, sub_self]
    simpa [sub_eq_zero] using h₁
  -- the multiplication is a multiple of the product of coordinates
  have hs : ∀ i, ∃ s : B i, IsUnit s ∧ ∀ x y, χ i (μ x y) = χ i x * χ i y * s := fun i => by
    choose t ht using fun y => hext i ((χ i).comp (μ.flip y))
    have ht' : ∀ x y, χ i (μ x y) = χ i x * t y := fun x y => ht y x
    let T : L →ₛₗ[φ i] B i :=
      { toFun := t
        map_add' := fun y z => hcancel i _ _ fun x => by
          rw [mul_add, ← ht', ← ht', ← ht', map_add, map_add]
        map_smul' := fun r y => hcancel i _ _ fun x => by
          rw [smul_eq_mul, mul_left_comm, ← ht', ← ht', map_smul, LinearMap.map_smulₛₗ,
            smul_eq_mul] }
    obtain ⟨s, hs⟩ := hext i T
    have h : ∀ x y, χ i (μ x y) = χ i x * χ i y * s := fun x y => by
      rw [ht', mul_assoc]
      exact congrArg (χ i x * ·) (hs y)
    refine ⟨s, isUnit_of_dvd_one ?_, h⟩
    refine Ideal.mem_span_singleton.1 ((Submodule.span_le (p := Ideal.span {s})).2 ?_
      ((hone i).symm ▸ Submodule.mem_top : (1 : B i) ∈ Submodule.span (B i) (Set.range (χ i))))
    rintro _ ⟨z, rfl⟩
    refine Submodule.span_induction (p := fun z _ => χ i z ∈ Ideal.span {s}) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a z _ hz => by
        rw [LinearMap.map_smulₛₗ, smul_eq_mul]
        exact Ideal.mul_mem_left _ _ hz)
      (hμ.symm ▸ Submodule.mem_top : z ∈ Submodule.span A {z | ∃ x y, μ x y = z})
    rintro _ ⟨x, y, rfl⟩
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s)
  choose s hsu hs using hs
  -- the unit
  have : ∀ i, Module.Finite (B i) (N i) := fun i => Module.Finite.equiv (E i)
  obtain ⟨S, hS⟩ := (finite_of_forall_baseChange hg hφ hcover).fg_top
  let Ψ : L →ₗ[A] (S → L) := LinearMap.pi fun x => μ.flip x
  let G : ∀ i, (S → L) →ₛₗ[φ i] (S → N i) := fun i =>
    { toFun := fun v x => g i (v x)
      map_add' := fun v w => funext fun x => map_add (g i) _ _
      map_smul' := fun r v => funext fun x => (g i).map_smulₛₗ r _ }
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 (mem_of_forall_mem_span
    (fun i => isSemilinearBaseChange_compLeft (hg i) (G i) fun _ _ => rfl) hφ hcover
    (P := LinearMap.range Ψ) (x := fun x : S => (x : L)) fun i => by
      have key : ∀ b ∈ Submodule.span (B i) (Set.range (χ i)),
          (fun x : S => (b * (χ i x * s i)) • e i) ∈
            Submodule.span (B i) (G i '' (LinearMap.range Ψ : Set (S → L))) := by
        intro b hb
        induction hb using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨a, rfl⟩ := hb
          refine Submodule.subset_span ⟨Ψ a, LinearMap.mem_range_self Ψ a, funext fun x => ?_⟩
          show g i (μ a x) = _
          rw [← hχ, hs, mul_assoc]
        | zero => simp only [zero_mul, zero_smul]; exact zero_mem _
        | add a b _ _ ha hb => simp only [add_mul, add_smul]; exact add_mem ha hb
        | smul r b _ hb =>
          have e : (fun x : S => ((r • b) * (χ i x * s i)) • e i) =
              r • fun x : S => (b * (χ i x * s i)) • e i := funext fun x => by
            rw [Pi.smul_apply, smul_smul, smul_eq_mul, mul_assoc r]
          rw [e]
          exact Submodule.smul_mem _ r hb
      obtain ⟨v, hv⟩ := (hsu i).exists_left_inv
      have h := key v (hone i ▸ Submodule.mem_top)
      refine (congrArg (· ∈ _) (funext fun x : S => ?_)).mp h
      show _ = g i x
      rw [← hχ, mul_left_comm, hv, mul_one])
  have hc' : ∀ x, μ c x = x := fun x => by
    have : μ c = LinearMap.id := LinearMap.ext_on hS fun x hx => congrFun hc ⟨x, hx⟩
    rw [this, LinearMap.id_apply]
  have hcs : ∀ i, χ i c * s i = 1 := fun i => hcancel i _ _ fun x => by
    rw [mul_one, ← mul_assoc, mul_comm (χ i x), ← hs, hc']
  refine ⟨c, (injective_iff_map_eq_zero (LinearMap.toSpanSingleton A L c)).2 fun a ha =>
    (Submodule.mem_bot A).1 (mem_of_forall_mem_span
      (fun i => isSemilinearBaseChange_toSemilinearMap (φ i)) hφ hcover fun i => ?_),
    fun x => Submodule.mem_span_singleton.1 (mem_of_forall_mem_span hg hφ hcover fun i => ?_)⟩
  · have h := congrArg (χ i) ha
    rw [LinearMap.toSpanSingleton_apply, LinearMap.map_smulₛₗ, map_zero, smul_eq_mul] at h
    have : φ i a = 0 := by rw [← mul_one (φ i a), ← hcs i, ← mul_assoc, h, zero_mul]
    show φ i a ∈ _
    rw [this]
    exact zero_mem _
  · have hx : g i x = (χ i x * s i) • g i c := by
      rw [← hχ i c, smul_smul, mul_assoc, mul_comm (s i), hcs, mul_one, hχ]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, Submodule.mem_span_singleton_self c, rfl⟩)

end LanglandsTheory
