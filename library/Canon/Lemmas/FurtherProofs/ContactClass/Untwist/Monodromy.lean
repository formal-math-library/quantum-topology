/-
The monodromy of an open book from which a twist is removed.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Book

/-!
# The monodromy after a twist is removed

When the twist of an annulus is removed from an open book, the other twist annuli stay twist annuli,
and the monodromy is the product of the other twists.

## Main results

* `FurtherProofs.ContactClass.IsRetwisted.isTwistAnnulus`
* `FurtherProofs.ContactClass.IsUntwisted.monodromy_eq`
-/

open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

/-- An injective map carries the twist of an annulus to the twist of its image. -/
theorem annulusTwist_comp {M N : Type*} {ι : M → N} (hι : Injective ι) {B : ℂ → M}
    (hB : InjOn B {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3}) (q : M) :
    annulusTwist (ι ∘ B) (ι q) = ι (annulusTwist B q) := by
  by_cases hq : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ B z = q
  · obtain ⟨z, h1, h2, rfl⟩ := hq
    rw [annulusTwist_apply hB (lt_of_lt_of_le (by norm_num) h1) (h2.trans_lt (by norm_num))]
    exact annulusTwist_apply (hι.comp_injOn hB) (lt_of_lt_of_le (by norm_num) h1)
        (h2.trans_lt (by norm_num))
  · rw [annulusTwist_eq_self fun z h1 h2 h3 => hq ⟨z, h1, h2, h3⟩]
    exact annulusTwist_eq_self fun z h1 h2 h3 => hq ⟨z, h1, h2, hι h3⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A B : ℂ → M} {ι : M → N}

/-- Every point comes from a point under the twist. -/
theorem IsTwistAnnulus.exists_annulusTwist_eq (hA : IsTwistAnnulus o L ρ A) (q : M) :
    ∃ p, annulusTwist A p = q := by
  by_cases hq : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ A z = q
  · obtain ⟨z, h1, h2, rfl⟩ := hq
    have hz := isRingTwist_planeUntwist.mem_ring
      (show z ∈ ring from ⟨lt_of_lt_of_le (by norm_num) h1, h2.trans_lt (by norm_num)⟩)
    exact ⟨A (planeUntwist z), by rw [annulusTwist_apply hA.injOn hz.1 hz.2,
      planeTwist_planeUntwist]⟩
  · exact ⟨q, annulusTwist_eq_self fun z h1 h2 h3 => hq ⟨z, h1, h2, h3⟩⟩

/-- The twist keeps the page. -/
theorem IsTwistAnnulus.annulusTwist_mem (hA : IsTwistAnnulus o L ρ A) {q : M}
    (hq : q ∈ {q | ρ q = -1} \ L.carrier) : annulusTwist A q ∈ {q | ρ q = -1} \ L.carrier := by
  by_cases hz : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ A z = q
  · obtain ⟨z, h1, h2, rfl⟩ := hz
    have hz : z ∈ ring := ⟨lt_of_lt_of_le (by norm_num) h1, h2.trans_lt (by norm_num)⟩
    rw [annulusTwist_apply hA.injOn hz.1 hz.2]
    exact hA.mapsTo (isRingTwist_planeTwist.mem_ring hz)
  · rwa [annulusTwist_eq_self fun z h1 h2 h3 => hz ⟨z, h1, h2, h3⟩]

/-- **The image of a twist annulus.**  A map that carries the binding to the binding and the page to
the page, and that near them is a local diffeomorphism and keeps the orientation, carries twist
annuli to twist annuli. -/
theorem IsTwistAnnulus.image (hB : IsTwistAnnulus o L ρ B)
    (hsm : ∀ q ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ q) (hι : Bijective ι)
    (hL : ∀ q, ι q ∈ L'.carrier ↔ q ∈ L.carrier) (hρ : ∀ q ∉ L.carrier, ρ' ∘ ι =ᶠ[𝓝 q] ρ)
    (hd : ∀ q, q ∈ L.carrier ∨ ρ q = -1 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q)
    (ho : ∀ q, ρ q = -1 → o.PreservesAt o' ι q) : IsTwistAnnulus o' L' ρ' (ι ∘ B) := by
  have hBd : ∀ {z : ℂ}, z ∈ ring → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (B z) := fun {z} hz =>
    hd _ (Or.inr (hB.mapsTo hz).1)
  have hBs : ∀ {z : ℂ}, z ∈ ring → MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) B z := fun {z} hz =>
    (hB.contMDiffOn.contMDiffAt (isOpen_ring.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcomp : ∀ {z : ℂ}, z ∈ ring → ∀ v, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ B) z v =
      mfderiv (𝓡 3) (𝓡 3) ι (B z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B z v) := fun {z} hz v =>
    mfderiv_comp_apply z ((hBd hz).contMDiffAt.mdifferentiableAt (by simp)) (hBs hz) v
  have hpage : ∀ {q : M}, ι q ∈ {q | ρ' q = -1} \ L'.carrier ↔ q ∈ {q | ρ q = -1} \ L.carrier :=
    fun {q} => ⟨fun hq => have h1 := fun hc => hq.2 ((hL q).2 hc)
      ⟨(hρ q h1).self_of_nhds.symm.trans hq.1, h1⟩,
      fun hq => ⟨(hρ q hq.2).self_of_nhds.trans hq.1, fun hc => hq.2 ((hL q).1 hc)⟩⟩
  refine ⟨fun z hz => ?_, hι.1.comp_injOn hB.injOn, fun z hz => hpage.2 (hB.mapsTo hz),
    fun z h1 h2 v w hvw => ?_, fun z h1 h2 b hb0 hb1 hb2 => ?_, fun q hq => ?_⟩
  · exact (ContMDiffAt.comp (g := ι) z (hBd hz).contMDiffAt
      (hB.contMDiffOn.contMDiffAt (isOpen_ring.mem_nhds hz))).contMDiffWithinAt
  · rw [hcomp ⟨h1, h2⟩, hcomp ⟨h1, h2⟩] at hvw
    exact hB.injective_mfderiv z h1 h2
      (((hBd ⟨h1, h2⟩).mfderivToContinuousLinearEquiv (by simp)).injective hvw)
  · have hz : z ∈ ring := ⟨h1, h2⟩
    have hz' := (hB.mapsTo hz).2
    let e := (hBd hz).mfderivToContinuousLinearEquiv (by simp)
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (B z)) :=
      b.map e.symm.toLinearEquiv
    have hb₀ : ∀ i, mfderiv (𝓡 3) (𝓡 3) ι (B z) (b₀ i) = b i := fun i => e.apply_symm_apply (b i)
    have h3 : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (B z) v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' (ι (B z)) (mfderiv (𝓡 3) (𝓡 3) ι (B z) v) := fun v => by
      have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ' (ι (B z)) :=
        (hBd hz).contMDiffAt_comp_iff.1 ((hsm _ hz').congr_of_eventuallyEq (hρ _ hz'))
      have h5 := mfderiv_comp_apply (B z) (h4.mdifferentiableAt (by simp))
        ((hBd hz).contMDiffAt.mdifferentiableAt (by simp)) v
      rwa [(hρ _ hz').mfderiv_eq] at h5
    have h4 : b₀.orientation = o.toFun (B z) := by
      refine hB.orientation_eq z h1 h2 b₀ (e.injective ?_) (e.injective ?_) ?_
      · exact (hb₀ _).trans (hb0.trans (hcomp hz _))
      · exact (hb₀ _).trans (hb1.trans (hcomp hz _))
      · rw [h3, hb₀, ← (hρ _ hz').self_of_nhds]
        exact hb2
    obtain ⟨c, hc, hbc⟩ := exists_basis_of_preservesAt (ho _ (hB.mapsTo hz).1) rfl b₀ h4
    rw [show b = c from Basis.eq_of_apply_eq fun i => (hb₀ i).symm.trans (hbc i)]
    exact hc
  · obtain ⟨q, rfl⟩ := hι.2 q
    have hmem : ∀ {q : M},
        ι q ∈ ({q | ρ' q = -1} \ L'.carrier) \ (ι ∘ B) '' Metric.sphere 0 (3 / 2) ↔
          q ∈ ({q | ρ q = -1} \ L.carrier) \ B '' Metric.sphere 0 (3 / 2) := fun {q} =>
      and_congr hpage (not_congr (by rw [image_comp, hι.1.mem_set_image]))
    obtain ⟨x, hx, hxL⟩ := hB.nonempty_closure_inter q (hmem.1 hq)
    have hc : ∀ {y}, y ∈ L.carrier ∨ ρ y = -1 → ContinuousAt ι y := fun {y} hy =>
      (hd y hy).contMDiffAt.continuousAt
    refine ⟨ι x, closure_mono ?_ (mem_closure_image (hc (Or.inl hxL)) hx), (hL x).2 hxL⟩
    refine (isPreconnected_connectedComponentIn.image ι fun y hy =>
      (hc (Or.inr ?_)).continuousWithinAt).subset_connectedComponentIn
        (mem_image_of_mem ι (mem_connectedComponentIn (hmem.1 hq))) ?_
    · exact (connectedComponentIn_subset _ _ hy).1.1
    · rintro _ ⟨y, hy, rfl⟩
      exact hmem.2 (connectedComponentIn_subset _ _ hy)

namespace IsRetwisted

variable {f : ℂ → ℂ} (hU : IsRetwisted f o T ρ H o' T' ρ' H' A ι)

include hU

/-- The bindings correspond. -/
theorem link_apply (i : Fin n) (t : ℝ) : L' i t = ι (L i t) := by
  rw [← T'.core, hU.tube_apply, T.core]

/-- A point lies on the new binding if it lies on the given one. -/
theorem mem_carrier_iff {q : M} : ι q ∈ L'.carrier ↔ q ∈ L.carrier := by
  constructor
  · intro hq
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, t, hU.bijective.1 ((hU.link_apply i t).symm.trans ht)⟩
  · intro hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, t, hU.link_apply i t⟩

variable (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)

include h hA

/-- Off the page of the cut the page turns correspond. -/
theorem turn_apply_of_angle_ne {q : M} (hq : q ∉ L.carrier) {t : ℝ}
    (ht : ∀ s ∈ uIcc 0 t, (Circle.exp s : ℂ) * ρ q ≠ Complex.I) : H' t (ι q) = ι (H t q) :=
  hU.turn_apply q t fun s hs hc => ht s hs <| by
    rw [← h.angle_turn s hq, h.angle_of_mem_cutRing hA hc]

/-- From the page of angle `π` to the page of angle `0` the page turns correspond. -/
theorem turn_lower {q : M} (hq : q ∉ L.carrier) (hρ : ρ q = -1) : H' π (ι q) = ι (H π q) := by
  refine hU.turn_apply_of_angle_ne h hA hq fun s hs hc => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hs
  rw [hρ] at hc
  have h1 := congrArg Complex.im hc
  simp only [Circle.coe_exp, mul_neg, mul_one, Complex.neg_im, Complex.exp_ofReal_mul_I_im,
    Complex.I_im] at h1
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2]

/-- **The twist annuli stay twist annuli.** -/
theorem isTwistAnnulus (hB : IsTwistAnnulus o L ρ B) : IsTwistAnnulus o' L' ρ' (ι ∘ B) :=
  hB.image h.contMDiffAt_angle hU.bijective (fun _ => hU.mem_carrier_iff)
    (fun _ _ => Eventually.of_forall hU.angle_apply)
    (fun q hq => hU.isLocalDiffeomorphAt q (h.notMem_cutRing hA hq))
    fun q hq => hU.preservesAt q (h.notMem_cutRing hA (Or.inr hq))

/-- The new manifold is connected if the given one is. -/
theorem connectedSpace [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (h' : IsTurnedBook o' T' ρ' H') (hn : 0 < n) : ConnectedSpace N := by
  have hP : IsPathConnected ({q | ρ q = ((-1 : Circle) : ℂ)} \ ⋃ i, range (L i)) :=
    FarFloer.Contact.isPathConnected_page hn h.isOpenBook.1 h.angle_tube (-1)
  have hPι : IsConnected (ι '' ({q | ρ q = ((-1 : Circle) : ℂ)} \ ⋃ i, range (L i))) := by
    refine hP.isConnected.image ι fun q hq => ContinuousAt.continuousWithinAt ?_
    exact (hU.isLocalDiffeomorphAt q (h.notMem_cutRing hA (Or.inr (by
      simpa using hq.1)))).contMDiffAt.continuousAt
  have hcompl : IsConnected (L'.carrier)ᶜ := by
    have h1 := (isConnected_univ (α := ℝ)).prod hPι
    have h2 := h1.image (fun p : ℝ × N => H' p.1 p.2) h'.contMDiff.continuous.continuousOn
    convert h2 using 1
    ext x
    constructor
    · intro hx
      let θ := Complex.arg (-ρ' x)
      have hθ : (Circle.exp θ : ℂ) = -ρ' x := by
        have h3 := Complex.norm_mul_exp_arg_mul_I (-ρ' x)
        rwa [norm_neg, h'.norm_angle x hx, Complex.ofReal_one, one_mul] at h3
      obtain ⟨q, hq⟩ := hU.bijective.2 (H' (-θ) x)
      refine ⟨(θ, ι q), ⟨mem_univ _, q, ⟨?_, fun hc => ?_⟩, rfl⟩, ?_⟩
      · have h3 := h'.angle_turn (-θ) hx
        rw [← hq, hU.angle_apply, ← neg_neg (ρ' x), ← hθ, mul_neg, ← Circle.coe_mul,
          ← Circle.exp_add, neg_add_cancel, Circle.exp_zero] at h3
        simpa using h3
      · exact h'.turn_notMem (-θ) hx (hq ▸ hU.mem_carrier_iff.2 hc)
      · show H' θ (ι q) = x
        rw [hq, ← h'.map_add, add_neg_cancel, h'.turn_zero]
    · rintro ⟨⟨t, _⟩, ⟨-, q, hq, rfl⟩, rfl⟩
      exact h'.turn_notMem t fun hc => hq.2 (hU.mem_carrier_iff.1 hc)
  have hdense : Dense (L'.carrier)ᶜ := fun x => by
    by_cases hx : x ∈ L'.carrier
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rw [← T'.core]
      have hc : Continuous fun w : ℂ => T' i (t, w) :=
        (T'.contMDiff i).continuous.comp (by fun_prop : Continuous fun w : ℂ => (t, w))
      refine closure_mono ?_ (mem_closure_image (f := fun w : ℂ => T' i (t, w)) hc.continuousAt
        (dense_compl_singleton (0 : ℂ) 0))
      rintro _ ⟨w, hw, rfl⟩
      exact FarFloer.Contact.notMem_iUnion_range_of_ne_zero T' i t hw
    · exact subset_closure hx
  rw [connectedSpace_iff_univ, ← hdense.closure_eq]
  exact hcompl.closure

end IsRetwisted

namespace IsUntwisted

variable (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) (h : IsTurnedBook o T ρ H)
  (hA : IsTwistAnnulus o L ρ A)

include hU h hA

/-- From the page of angle `0` to the page of angle `π` the page turns differ by the twist. -/
theorem turn_upper {p q : M} (hq : q ∉ L.carrier) (hρ : ρ q = 1)
    (hp : annulusTwist A p = H π q) : H' π (ι q) = ι p := by
  have hinv : ∀ {x : M}, x = H π q → H (-π) x = q := fun {x} hx => by
    rw [hx, ← h.map_add, neg_add_cancel, h.turn_zero]
  by_cases hpA : p ∈ A '' ring
  · obtain ⟨w, hw, rfl⟩ := hpA
    rw [annulusTwist_apply hA.injOn hw.1 hw.2] at hp
    have h1 := hU.turn_annulus _ (isRingTwist_planeTwist.mem_ring hw)
    rwa [hinv hp, planeUntwist_planeTwist] at h1
  · rw [annulusTwist_eq_self fun z h1 h2 h3 => hpA ⟨z,
      ⟨lt_of_lt_of_le (by norm_num) h1, h2.trans_lt (by norm_num)⟩,
      h3⟩] at hp
    rw [hp]
    refine hU.turn_apply q π fun s hs hc => hpA ?_
    have hs2 : s = π / 2 := by
      have h1 := h.angle_of_mem_cutRing hA hc
      rw [h.angle_turn s hq, hρ, mul_one] at h1
      rw [uIcc_of_le Real.pi_pos.le] at hs
      have h2 := congrArg Complex.re h1
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.I_re] at h2
      exact Real.injOn_cos hs ⟨div_nonneg Real.pi_pos.le zero_le_two, half_le_self Real.pi_pos.le⟩
        (h2.trans Real.cos_pi_div_two.symm)
    obtain ⟨z, hz, he⟩ := hc
    refine ⟨z, ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩, ?_⟩
    rw [hp, show π = π / 2 + s by rw [hs2]; ring, h.map_add, ← he]
    show A z = H (π / 2) (H (-(π / 2)) (A z))
    rw [← h.map_add, add_neg_cancel, h.turn_zero]

/-- **The monodromy loses the twist.**  If the monodromy of the given open book is the twist of `A`
after the twists of a list of annuli, that of the new one is the product of the twists of the
list. -/
theorem monodromy_eq {l : List (ℂ → M)} (hl : ∀ B ∈ l, IsTwistAnnulus o L ρ B)
    (hm : ∀ q ∉ L.carrier, ρ q = -1 →
      H π (H π q) = ((A :: l).map annulusTwist).foldr (· ∘ ·) id q)
    {x : N} (hx : x ∉ L'.carrier) (hρ : ρ' x = -1) :
    H' π (H' π x) = ((l.map (ι ∘ ·)).map annulusTwist).foldr (· ∘ ·) id x := by
  obtain ⟨q, rfl⟩ := hU.bijective.2 x
  have hq : q ∉ L.carrier := fun hc => hx (hU.mem_carrier_iff.2 hc)
  have hρq : ρ q = -1 := by rwa [hU.angle_apply] at hρ
  have hfold : ∀ l : List (ℂ → M), (∀ B ∈ l, IsTwistAnnulus o L ρ B) →
      ((l.map (ι ∘ ·)).map annulusTwist).foldr (· ∘ ·) id (ι q) =
        ι ((l.map annulusTwist).foldr (· ∘ ·) id q) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons B l ih =>
      intro hl
      have h1 := ih fun C hC => hl C (List.mem_cons_of_mem B hC)
      exact (congrArg (annulusTwist (ι ∘ B)) h1).trans
        (annulusTwist_comp hU.bijective.1 (hl B List.mem_cons_self).injOn _)
  rw [hU.turn_lower h hA hq hρq, hfold l hl]
  refine hU.turn_upper h hA (h.turn_notMem π hq) ?_ (hm q hq hρq).symm
  rw [h.angle_turn π hq, hρq, Circle.coe_exp, Complex.exp_pi_mul_I, neg_mul_neg, one_mul]

end IsUntwisted

end FurtherProofs.ContactClass
