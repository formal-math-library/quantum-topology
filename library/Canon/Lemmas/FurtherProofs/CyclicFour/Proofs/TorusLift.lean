/-
Maps of the capped torus lifted to a covering.
-/
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordModel

/-!
# Maps of the capped torus lifted to a covering

A lift of a map over a compact set extends to a neighbourhood.  A map near the capped torus lifts
to a covering as soon as the circle which is not capped does.

## Main results

* `FurtherProofs.CyclicFour.exists_lift_near`: lifts over compact sets extend.
* `FurtherProofs.CyclicFour.exists_lift_cappedTorus`: the capped torus.
-/

open Set Function Filter Topology Metric SimplyConnectedFour
open scoped unitInterval

noncomputable section

namespace FurtherProofs.CyclicFour

variable {Y E B : Type*} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **Lifts near a compact set.**  A compact graph `K` which lifts the map `f` to a covering
extends to a lift near its projection. -/
theorem exists_lift_near [T2Space Y] [Nonempty E] (hp : IsCoveringMap p) {U : Set Y}
    (hU : IsOpen U) {f : Y → B} (hf : ContinuousOn f U) {K : Set (Y × E)} (hK : IsCompact K)
    (hKU : ∀ z ∈ K, z.1 ∈ U ∧ f z.1 = p z.2) (hinj : InjOn Prod.fst K) :
    ∃ (V : Set Y) (fl : Y → E), IsOpen V ∧ V ⊆ U ∧ ContinuousOn fl V ∧ (∀ y ∈ V, p (fl y) = f y) ∧
      ∀ z ∈ K, z.1 ∈ V ∧ fl z.1 = z.2 := by
  classical
  let π : {z : ↥U × E // f z.1 = p z.2} → ↥U := fun z => z.1.1
  have hπ : IsCoveringMap π :=
    IsCoveringMap.pullback_fst hp (q := fun y : ↥U => f y) hf.domRestrict
  let ι : {z : ↥U × E // f z.1 = p z.2} → Y × E := fun z => (z.1.1, z.1.2)
  have hι : IsEmbedding ι :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  have hKι : K ⊆ range ι := fun z hz => ⟨⟨(⟨z.1, (hKU z hz).1⟩, z.2), (hKU z hz).2⟩, rfl⟩
  have hK' : IsCompact (ι ⁻¹' K) := hι.isInducing.isCompact_preimage' hK hKι
  obtain ⟨W, hW, hKW, hWinj⟩ := InjOn.exists_isOpen_superset (f := π) (s := ι ⁻¹' K)
    (fun a ha b hb hab => hι.injective (hinj ha hb (congrArg Subtype.val hab))) hK'
    (fun a _ => hπ.continuous.continuousAt)
    fun a _ => (hπ.isLocalHomeomorph.isLocallyInjective a).imp
      fun u hu => ⟨hu.1.mem_nhds hu.2.1, hu.2.2⟩
  let s : Y → E := fun y => if h : ∃ z ∈ W, (π z : Y) = y then h.choose.1.2 else Classical.arbitrary E
  have hs : ∀ z ∈ W, s (π z) = z.1.2 := fun z hz => by
    have h : ∃ z' ∈ W, (π z' : Y) = π z := ⟨z, hz, rfl⟩
    show (if h : ∃ z' ∈ W, (π z' : Y) = π z then h.choose.1.2 else _) = _
    rw [dif_pos h, hWinj h.choose_spec.1 hz (Subtype.ext h.choose_spec.2)]
  have hop : IsOpenMap (Subtype.val ∘ π) := hU.isOpenMap_subtype_val.comp hπ.isLocalHomeomorph.isOpenMap
  refine ⟨Subtype.val ∘ π '' W, s, hop W hW, ?_, ?_, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.1.1.2
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt fun O hO => ?_
    rw [comp_apply, hs z hz] at hO
    have h1 : (fun z' : {z : ↥U × E // f z.1 = p z.2} => z'.1.2) ⁻¹' O ∩ W ∈ 𝓝 z :=
      inter_mem ((continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hO)
        (hW.mem_nhds hz)
    refine Filter.mem_map.2 (mem_of_superset (hop.image_mem_nhds h1) ?_)
    rintro _ ⟨z', ⟨hO', hW'⟩, rfl⟩
    show s (π z') ∈ O
    rw [hs z' hW']
    exact hO'
  · rintro _ ⟨z, hz, rfl⟩
    rw [comp_apply, hs z hz]
    exact z.2.symm
  · obtain ⟨w, rfl⟩ := hKι hz
    exact ⟨⟨w, hKW hz, rfl⟩, hs w (hKW hz)⟩

/-- **The capped torus lifts** when its circle which is not capped does. -/
theorem exists_lift_cappedTorus (hp : IsCoveringMap p) {Γ : ℂ × ℂ → B} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hΓ : ContinuousOn Γ U) (hTU : cappedTorus ⊆ U) (c : C(Circle, E))
    (hc : ∀ θ : Circle, p (c θ) = Γ (θ, 1)) :
    ∃ (V : Set (ℂ × ℂ)) (Γl : ℂ × ℂ → E), IsOpen V ∧ cappedTorus ⊆ V ∧ ContinuousOn Γl V ∧
      (∀ w ∈ V, p (Γl w) = Γ w) ∧ ∀ θ : Circle, Γl (θ, 1) = c θ := by
  have : Nonempty E := ⟨c 1⟩
  have hcap : ∀ z ∈ closedBall (0 : ℂ) 1, ((-1 : ℂ), z) ∈ U := fun z hz => hTU (Or.inr ⟨rfl, hz⟩)
  have htor : ∀ θ θ' : Circle, ((θ : ℂ), (θ' : ℂ)) ∈ U := fun θ θ' => hTU (Or.inl
    ⟨mem_sphere_zero_iff_norm.2 θ.norm_coe, mem_sphere_zero_iff_norm.2 θ'.norm_coe⟩)
  -- the lift of the cap, along rays from `1`
  let ray : I × ↥(closedBall (0 : ℂ) 1) → ℂ := fun q => (1 - (q.1 : ℝ)) • (1 : ℂ) + (q.1 : ℝ) • (q.2 : ℂ)
  have hray : ∀ q, ray q ∈ closedBall (0 : ℂ) 1 := fun q =>
    convex_closedBall (0 : ℂ) 1 (by simp) q.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  let H : C(I × ↥(closedBall (0 : ℂ) 1), B) := ⟨fun q => Γ (-1, ray q),
    hΓ.comp_continuous (by fun_prop) fun q => hcap _ (hray q)⟩
  have hH0 : ∀ a, H (0, a) = p ((ContinuousMap.const _ (c (-1)) : C(↥(closedBall (0 : ℂ) 1), E)) a) :=
    fun a => by simp [H, ray, hc]
  set L := hp.liftHomotopy H _ hH0
  have hL : ∀ q, p (L q) = H q := congrFun (hp.liftHomotopy_lifts H _ hH0)
  have hL1 : ∀ a : ↥(closedBall (0 : ℂ) 1), p (L (1, a)) = Γ (-1, a) := fun a => by
    rw [hL]
    simp [H, ray]
  have hone : L (1, ⟨1, by simp⟩) = c (-1) := by
    rw [hp.const_of_comp (g := fun t : I => L (t, ⟨1, by simp⟩)) (by fun_prop)
      (fun t t' => by rw [hL, hL]; simp [H, ray]) 1 0]
    exact hp.liftHomotopy_zero H _ hH0 _
  -- the lift of the torus, along the capped circles
  let e : ℝ → Circle := fun s => Circle.exp (2 * Real.pi * s)
  have he : Continuous e := by fun_prop
  obtain ⟨T, hT, hpT, hT0⟩ := DiscEmbedding.exists_continuous_lift hp
    (Φ := fun q : ℝ × Circle => Γ (q.2, e q.1))
    (hΓ.comp_continuous (by fun_prop) fun q => htor _ _) c.continuous fun θ => by simp [e, hc]
  have hbd : ∀ θ : Circle, (θ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 θ.norm_coe.le
  have hA : ∀ s, T (s, -1) = L (1, ⟨e s, hbd _⟩) := fun s => by
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun s : ℝ => T (s, -1))
      (g₂ := fun s => L (1, ⟨e s, hbd _⟩)) (by fun_prop) (by fun_prop) (funext fun s => ?_) 0 ?_) s
    · simp [hpT, hL1]
    · rw [hT0, ← hone]
      simp [e]
  have hB : ∀ s s', e s = e s' → ∀ θ, T (s, θ) = T (s', θ) := fun s s' h θ => by
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun θ : Circle => T (s, θ)) (g₂ := fun θ => T (s', θ))
      (by fun_prop) (by fun_prop) (funext fun θ => ?_) (-1) ?_) θ
    · simp [hpT, h]
    · simp only [hA, h]
  let K : Set ((ℂ × ℂ) × E) :=
    (fun q : ℝ × Circle => (((q.2 : ℂ), (e q.1 : ℂ)), T q)) '' (Icc (-1) 1 ×ˢ univ) ∪
      range fun a : ↥(closedBall (0 : ℂ) 1) => (((-1 : ℂ), (a : ℂ)), L (1, a))
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_univ).image (by fun_prop)).union
    (isCompact_range (by fun_prop))
  have hKp : ∀ z ∈ K, z.1 ∈ U ∧ Γ z.1 = p z.2 := by
    rintro _ (⟨⟨s, θ⟩, -, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨htor _ _, (hpT _).symm⟩
    · exact ⟨hcap _ a.2, (hL1 a).symm⟩
  have hinj : InjOn Prod.fst K := by
    have hmix : ∀ (s : ℝ) (θ : Circle) (a : ↥(closedBall (0 : ℂ) 1)), (θ : ℂ) = -1 →
        (e s : ℂ) = a → T (s, θ) = L (1, a) := fun s θ a h1 h2 => by
      obtain rfl : θ = -1 := Circle.ext (by simpa using h1)
      rw [hA]
      exact congrArg (fun a => L (1, a)) (Subtype.ext h2)
    rintro _ (⟨⟨s, θ⟩, -, rfl⟩ | ⟨a, rfl⟩) _ (⟨⟨s', θ'⟩, -, rfl⟩ | ⟨a', rfl⟩) h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl := Circle.ext h1
      exact Prod.ext h (hB s s' (Circle.ext h2) θ)
    · exact Prod.ext h (hmix s θ a' (congrArg Prod.fst h) (congrArg Prod.snd h))
    · exact Prod.ext h (hmix s' θ' a (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm).symm
    · obtain rfl : a = a' := Subtype.ext (congrArg Prod.snd h)
      rfl
  obtain ⟨V, Γl, hV, -, hΓl, hpΓ, hKV⟩ := exists_lift_near hp hU hΓ hK hKp hinj
  have hmem : ∀ θ : Circle, ∃ s ∈ Icc (-1 : ℝ) 1, e s = θ := fun θ => by
    refine ⟨Complex.arg θ / (2 * Real.pi), ?_, ?_⟩
    · have h1 := Complex.neg_pi_lt_arg (θ : ℂ)
      have h2 := Complex.arg_le_pi (θ : ℂ)
      have h3 := Real.pi_pos
      constructor
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · rw [div_le_one (by positivity)]
        linarith
    · show Circle.exp (2 * Real.pi * _) = θ
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Circle.exp_arg θ
  refine ⟨V, Γl, hV, ?_, hΓl, hpΓ, fun θ => ?_⟩
  · rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨rfl : a = -1, hb⟩)
    · obtain ⟨s, hs, hsb⟩ := hmem ⟨b, hb⟩
      have h := (hKV _ (Or.inl ⟨(s, ⟨a, ha⟩), ⟨hs, trivial⟩, rfl⟩)).1
      simp only [hsb] at h
      exact h
    · exact (hKV _ (Or.inr ⟨⟨b, hb⟩, rfl⟩)).1
  · have h := (hKV _ (Or.inl ⟨(0, θ), ⟨by simp, trivial⟩, rfl⟩)).2
    simpa [e, hT0] using h

end FurtherProofs.CyclicFour
