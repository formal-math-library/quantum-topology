/-
The union of two webs divides the four-orbifold which joins the webs and their sum.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.TubeBridge

/-!
# A neck in the bordism of a sum

Let each of two webs contain an unknotted circle which lies apart from the rest.  The cylinders over
their bifolds and that of the Hopf link are glued along the boundaries of tubes about the circles at
the time zero.  The result contains the bifold of the union of the rests, and this divides it.

## Main result

* `FurtherProofs.WebHomology.exists_sumNeck`
-/

open scoped Manifold Quaternion Topology
open Set Real

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonKnot.Join (IsCut)
open InstantonWeb (ThreeSphere)
open Orbifold TightWeb

variable {A B C M : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace M] {e : Bool → OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)}
  {P : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)} {η α β ε : ℝ}

/-- The cylinders over `C` and over the sphere are glued by the maps `j` and `i`.  Over the part of
the sphere where the function `t` is small, the map `P` of the sphere is the first one. -/
private structure IsSide (t : ThreeSphere → ℝ) (c : C ≃ₜ ThreeSphere)
    (j : OpenPartialHomeomorph (ℝ × C) M) (i : OpenPartialHomeomorph (ℝ × ThreeSphere) M)
    (P : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere)) (α β : ℝ) : Prop where
  sign_neg_eq {p q} (hp : p ∈ j.source) (hq : q ∈ i.source) (h : j p = i q) :
    SignType.sign (-q.1) = SignType.sign p.1
  apply_eq {p} (hp : p ∈ P.source) (h : t p.2 < -α) : j (p.1, c.symm p.2) = i (P p)
  lt_of_mem {p} (hp : p ∈ P.source) (h : i (P p) ∈ j.target) : t p.2 < -α
  mem_source (s : ℝ) {x} (h : t x < -α) : (s, c.symm x) ∈ j.source
  neg_lt_of_mem {s : ℝ} {x} (h : t x < -α) (h' : j (s, c.symm x) ∈ i.target) : -β < t x

/-- The values of the map of the sphere. -/
private theorem apply_mem_source {i : OpenPartialHomeomorph (ℝ × ThreeSphere) M}
    (hP : P.source = {p | |p.1| < η ∧ |torusHeight p.2| < β})
    (hP' : ∀ p ∈ P.source, torusHeight (P p).2 = -torusHeight p.2)
    (hi : i.source = {p | ∀ b, tubeHeight b p < β}) {p : ℝ × ThreeSphere} (hp : p ∈ P.source) :
    P p ∈ i.source := by
  rw [hi]
  intro b
  have h2 := abs_lt.1 (hP.le hp).2
  refine (tubeHeight_le b (P p)).trans_lt ?_
  rw [hP' p hp]
  cases b
  · exact neg_lt.1 h2.1
  · exact (neg_neg _).trans_lt h2.2

/-- Cylinders which are glued along the boundary of a tube. -/
private theorem isSide {b : Bool} (he : (e b).source = {p | |tubeHeight b p| < 1})
    (he' : ∀ p ∈ (e b).source, tubeHeight b (e b p) = -tubeHeight b p ∧ e b (e b p) = p ∧
      (0 < (e b p).1 ↔ p.1 < 0))
    (hP : P.source = {p | |p.1| < η ∧ |torusHeight p.2| < β})
    (hP' : ∀ p ∈ P.source, torusHeight (P p).2 = -torusHeight p.2)
    (hPb : ∀ p ∈ P.source, tubeHeight b p = bif b then -torusHeight p.2 else torusHeight p.2)
    (hPe : ∀ p ∈ P.source, tubeHeight b p < -α → P p = e b p) (hα : 0 < α) (hβ : β < 1)
    {c : C ≃ₜ ThreeSphere} {j : OpenPartialHomeomorph (ℝ × C) M}
    {i : OpenPartialHomeomorph (ℝ × ThreeSphere) M}
    (hj : j.source = {p | tubeHeight b (p.1, c p.2) < -α})
    (hi : i.source = {p | ∀ b, tubeHeight b p < β})
    (hji : ∀ p ∈ j.source, ∀ q ∈ i.source, j p = i q ↔
      -β < tubeHeight b (p.1, c p.2) ∧ e b (p.1, c p.2) = q) :
    IsSide (fun x => bif b then -torusHeight x else torusHeight x) c j i P α β := by
  have h2 {p q} (hp : p ∈ j.source) (hq : q ∈ i.source) (h : j p = i q) :
      (p.1, c p.2) ∈ (e b).source ∧ e b (p.1, c p.2) = q ∧ α < tubeHeight b q ∧
        q ∈ (e b).source := by
    obtain ⟨h3, rfl⟩ := (hji p hp q hq).1 h
    have h4 : tubeHeight b (p.1, c p.2) < -α := hj.le hp
    have h5 : |tubeHeight b (p.1, c p.2)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h6 := (he' _ (he.ge h5)).1
    refine ⟨he.ge h5, rfl, by linarith, he.ge ?_⟩
    show |tubeHeight b _| < 1
    rwa [h6, abs_neg]
  have h3 (s x) (h : (bif b then -torusHeight x else torusHeight x) < -α) :
      (s, c.symm x) ∈ j.source := by
    rw [hj]
    show tubeHeight b (s, c (c.symm x)) < _
    rw [c.apply_symm_apply]
    exact (tubeHeight_le b _).trans_lt h
  refine ⟨fun {p q} hp hq h => ?_, fun {p} hp h => ?_, fun {p} hp h => ?_, fun s x => h3 s x,
    fun {s x} h h4 => ?_⟩
  · obtain ⟨h4, rfl, -, h5⟩ := h2 hp hq h
    have h6 := (he' _ h4).2
    have h7 := (he' _ h5).2.2
    rw [h6.1] at h7
    rcases lt_trichotomy p.1 0 with h8 | h8 | h8
    · rw [sign_neg h8, sign_neg (neg_neg_of_pos (h6.2.2 h8))]
    · have h9 : (e b (p.1, c p.2)).1 = 0 :=
        le_antisymm (not_lt.1 fun h9 => (h6.2.1 h9).ne h8) (not_lt.1 fun h9 => (h7.2 h9).ne' h8)
      rw [h9, h8, neg_zero]
    · rw [sign_pos h8, sign_pos (neg_pos.2 (h7.1 h8))]
  · refine (hji _ (h3 _ _ h) _ (apply_mem_source hP hP' hi hp)).2 ?_
    show -β < tubeHeight b (p.1, c (c.symm p.2)) ∧ e b (p.1, c (c.symm p.2)) = P p
    rw [c.apply_symm_apply]
    refine ⟨(hPb p hp).symm ▸ ?_, (hPe p hp ((hPb p hp).trans_lt h)).symm⟩
    have h4 := abs_lt.1 (hP.le hp).2
    cases b
    · exact h4.1
    · exact neg_lt_neg h4.2
  · have h4 := (h2 (j.map_target h) (apply_mem_source hP hP' hi hp)
      (j.right_inv h)).2.2.1.trans_le (tubeHeight_le b (P p))
    rw [hP' p hp] at h4
    cases b
    · exact lt_neg.1 h4
    · exact neg_lt_neg (h4.trans_eq (neg_neg _))
  · have h5 := ((hji _ (h3 s x h) _ (i.map_target h4)).1 (i.right_inv h4).symm).1
    have h6 : -β < tubeHeight b (s, c (c.symm x)) := h5
    rw [c.apply_symm_apply] at h6
    exact h6.trans_le (tubeHeight_le b _)

section Glued

variable {a : A ≃ₜ ThreeSphere} {b : B ≃ₜ ThreeSphere} {jA : OpenPartialHomeomorph (ℝ × A) M}
  {jB : OpenPartialHomeomorph (ℝ × B) M} {jE : OpenPartialHomeomorph (ℝ × ThreeSphere) M}
  (hA : IsSide torusHeight a jA jE P α β) (hB : IsSide (fun x => -torusHeight x) b jB jE P α β)
  (hAB : Disjoint jA.target jB.target) (hM : jA.target ∪ jE.target ∪ jB.target = univ)

include hA hB hAB hM

/-- The sign of the time. -/
private theorem exists_sign : ∃ σ : M → SignType, (∀ v ≠ 0, IsOpen {z | σ z = v}) ∧
    (∀ p ∈ jA.source, SignType.sign p.1 = σ (jA p)) ∧
      (∀ p ∈ jB.source, SignType.sign p.1 = σ (jB p)) ∧
        ∀ p ∈ jE.source, SignType.sign (-p.1) = σ (jE p) := by
  have h0 (z : M) : ∃ σ : SignType, (∀ p ∈ jA.source, jA p = z → SignType.sign p.1 = σ) ∧
      (∀ p ∈ jB.source, jB p = z → SignType.sign p.1 = σ) ∧
        ∀ p ∈ jE.source, jE p = z → SignType.sign (-p.1) = σ := by
    have h1 {p q} (hp : p ∈ jA.source) (hq : q ∈ jB.source) : jA p ≠ jB q := fun h =>
      disjoint_left.1 hAB (jA.map_source hp) (h ▸ jB.map_source hq)
    rcases hM.ge (mem_univ z) with (hz | hz) | hz
    · obtain ⟨p, hp, rfl⟩ := jA.image_source_eq_target.ge hz
      exact ⟨_, fun q hq h => by rw [jA.injOn hq hp h], fun q hq h => (h1 hp hq h.symm).elim,
        fun q hq h => hA.sign_neg_eq hp hq h.symm⟩
    · obtain ⟨p, hp, rfl⟩ := jE.image_source_eq_target.ge hz
      exact ⟨_, fun q hq h => (hA.sign_neg_eq hq hp h).symm,
        fun q hq h => (hB.sign_neg_eq hq hp h).symm, fun q hq h => by rw [jE.injOn hq hp h]⟩
    · obtain ⟨p, hp, rfl⟩ := jB.image_source_eq_target.ge hz
      exact ⟨_, fun q hq h => (h1 hq hp h).elim, fun q hq h => by rw [jB.injOn hq hp h],
        fun q hq h => hB.sign_neg_eq hp hq h.symm⟩
  choose σ hσA hσB hσE using h0
  have h1 {Z : Type} [TopologicalSpace Z] (j : OpenPartialHomeomorph Z M) {t : Z → ℝ}
      (ht : Continuous t) (h : ∀ p ∈ j.source, SignType.sign (t p) = σ (j p)) {z : M}
      (hz : z ∈ j.target) (h0 : σ z ≠ 0) : ContinuousAt σ z := by
    have h1 : SignType.sign (t (j.symm z)) = σ z :=
      (h _ (j.map_target hz)).trans (congrArg σ (j.right_inv hz))
    refine (j.continuousAt_iff_continuousAt_comp_right hz).2 (ContinuousAt.congr
      ((continuousAt_sign_of_ne_zero (sign_ne_zero.1 (h1.trans_ne h0))).comp ht.continuousAt) ?_)
    filter_upwards [j.open_source.mem_nhds (j.map_target hz)] with p hp using h p hp
  refine ⟨σ, fun v hv => isOpen_iff_mem_nhds.2 fun z hz => ContinuousAt.preimage_mem_nhds ?_
    ((isOpen_discrete {v}).mem_nhds hz), fun p hp => hσA _ p hp rfl, fun p hp => hσB _ p hp rfl,
    fun p hp => hσE _ p hp rfl⟩
  have h0 : σ z ≠ 0 := fun h => hv (hz.symm.trans h)
  rcases hM.ge (mem_univ z) with (h | h) | h
  · exact h1 jA continuous_fst (fun p hp => hσA _ p hp rfl) h h0
  · exact h1 jE continuous_fst.neg (fun p hp => hσE _ p hp rfl) h h0
  · exact h1 jB continuous_fst (fun p hp => hσB _ p hp rfl) h h0

/-- The neck as a map of the cylinder over the sphere. -/
private theorem exists_map (hα : 0 < α) (hαβ : α < β)
    (hP : P.source = {p | |p.1| < η ∧ |torusHeight p.2| < β})
    (hPE : ∀ p ∈ P.source, P p ∈ jE.source) :
    ∃ f : ℝ × ThreeSphere → M, (∀ p, torusHeight p.2 < -α → f p = jA (p.1, a.symm p.2)) ∧
      (∀ p, α < torusHeight p.2 → f p = jB (p.1, b.symm p.2)) ∧
      (∀ p ∈ P.source, f p = jE (P p)) ∧ (∀ p, |p.1| < η →
        (f p ∈ jA.target → torusHeight p.2 < -α) ∧ (f p ∈ jB.target → α < torusHeight p.2) ∧
          (f p ∈ jE.target → |torusHeight p.2| < β)) ∧ InjOn f {p | |p.1| < η} := by
  have h0 (p : ℝ × ThreeSphere) : ∃ z : M, (torusHeight p.2 < -α → z = jA (p.1, a.symm p.2)) ∧
      (α < torusHeight p.2 → z = jB (p.1, b.symm p.2)) ∧ (p ∈ P.source → z = jE (P p)) := by
    by_cases h1 : torusHeight p.2 < -α
    · exact ⟨_, fun _ => rfl, fun h => by linarith, fun h => hA.apply_eq h h1⟩
    by_cases h2 : α < torusHeight p.2
    · exact ⟨_, fun h => (h1 h).elim, fun _ => rfl, fun h => hB.apply_eq h (neg_lt_neg h2)⟩
    · exact ⟨_, fun h => (h1 h).elim, fun h => (h2 h).elim, fun _ => rfl⟩
  choose f hfA hfB hfE using h0
  have h1 {p} (hp : |p.1| < η) (h : f p ∈ jA.target) : torusHeight p.2 < -α := by
    by_contra h1
    rcases lt_or_ge α (torusHeight p.2) with h2 | h2
    · rw [hfB p h2] at h
      exact disjoint_left.1 hAB h (jB.map_source (hB.mem_source _ (neg_lt_neg h2)))
    · have h3 := hP.ge ⟨hp, (abs_le.2 ⟨not_lt.1 h1, h2⟩).trans_lt hαβ⟩
      rw [hfE p h3] at h
      exact h1 (hA.lt_of_mem h3 h)
  have h2 {p} (hp : |p.1| < η) (h : f p ∈ jB.target) : α < torusHeight p.2 := by
    by_contra h1
    rcases lt_or_ge (torusHeight p.2) (-α) with h2 | h2
    · rw [hfA p h2] at h
      exact disjoint_left.1 hAB (jA.map_source (hA.mem_source _ h2)) h
    · have h3 := hP.ge ⟨hp, (abs_le.2 ⟨h2, not_lt.1 h1⟩).trans_lt hαβ⟩
      rw [hfE p h3] at h
      exact h1 (neg_lt_neg_iff.1 (hB.lt_of_mem h3 h))
  have h3 {p} (h : f p ∈ jE.target) : |torusHeight p.2| < β := by
    by_contra h1
    rcases le_abs.1 (not_lt.1 h1) with h2 | h2
    · have h3 := hαβ.trans_le h2
      rw [hfB p h3] at h
      linarith [hB.neg_lt_of_mem (neg_lt_neg h3) h]
    · have h3 : torusHeight p.2 < -α := by linarith
      rw [hfA p h3] at h
      linarith [hA.neg_lt_of_mem h3 h]
  refine ⟨f, hfA, hfB, hfE, fun p hp => ⟨h1 hp, h2 hp, h3⟩, fun p hp q hq h => ?_⟩
  rcases hM.ge (mem_univ (f p)) with (h4 | h4) | h4
  · have h5 := h1 hp h4
    have h6 := h1 hq (h ▸ h4)
    rw [hfA p h5, hfA q h6] at h
    have h7 := jA.injOn (hA.mem_source _ h5) (hA.mem_source _ h6) h
    exact Prod.ext (congrArg Prod.fst h7 :) (a.symm.injective (congrArg Prod.snd h7))
  · have h5 := hP.ge ⟨hp, h3 h4⟩
    have h6 := hP.ge ⟨hq, h3 (h ▸ h4)⟩
    rw [hfE p h5, hfE q h6] at h
    exact P.injOn h5 h6 (jE.injOn (hPE _ h5) (hPE _ h6) h)
  · have h5 := h2 hp h4
    have h6 := h2 hq (h ▸ h4)
    rw [hfB p h5, hfB q h6] at h
    have h7 := jB.injOn (hB.mem_source _ (neg_lt_neg h5)) (hB.mem_source _ (neg_lt_neg h6)) h
    exact Prod.ext (congrArg Prod.fst h7 :) (b.symm.injective (congrArg Prod.snd h7))

end Glued

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) A] [OrbifoldSpace (𝓡 3) B]
  [OrbifoldSpace (𝓡 3) N] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} {TB : MetricFrame (𝓡 3) B 3}
  {FB : QuaternionBundle TB} {TN : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle TN}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {G : QuaternionBundle T}

/-- A cylinder is embedded by way of another one.  The time is multiplied by a constant. -/
private theorem agreesAt_mul (hη : 0 < η) {j : OpenPartialHomeomorph (ℝ × A) M}
    (hj : FA.cylinder.AgreesAlong G.toMetricBundle j) {w : N → A} {p : ℝ × N}
    (hw : F.AgreesAt FA.toMetricBundle w p.2) (hp : (η * p.1, w p.2) ∈ j.source) {f : ℝ × N → M}
    (hf : ∀ᶠ q in 𝓝 p, f q = j (η * q.1, w q.2)) :
    F.cylinder.AgreesAt G.toMetricBundle f p := by
  have h0 : F.cylinder.AgreesAt F.cylinder.toMetricBundle (fun p => (η * p.1, p.2)) p := by
    refine MetricBundle.AgreesAlong.agreesAt
      (j := (Homeomorph.mulLeft₀ η hη.ne').toOpenPartialHomeomorph.prod (.refl N))
      ((MetricBundle.AgreesAlong.refl F.toMetricBundle).prod
        (contDiff_const.mul contDiff_id).contDiffOn (contDiff_const.mul contDiff_id).contDiffOn
          fun r _ => ?_) ⟨mem_univ _, mem_univ _⟩
    have h1 : HasDerivAt (fun r : ℝ => η * r) (η * 1) r := (hasDerivAt_id r).const_mul η
    exact (mul_one η ▸ hη).trans_eq h1.deriv.symm
  have h1 := (hj.agreesAt hp).comp (a := Prod.map id w) (w := (η * p.1, p.2)) (hw.prodMap _)
  exact (h1.comp (a := fun q : ℝ × N => (η * q.1, q.2)) (w := p) h0).congr hf

/-- Bundles which agree along a map agree along its inverse. -/
private theorem agreesAt_symm {a : A ≃ₜ ThreeSphere} {d : N ≃ₜ ThreeSphere} {x : N}
    (h : FA.AgreesAt F.toMetricBundle (fun x => d.symm (a x)) (a.symm (d x))) :
    F.AgreesAt FA.toMetricBundle (fun x => a.symm (d x)) x := by
  have h1 := MetricBundle.AgreesAt.of_comp_eq (f := fun x => a.symm (d x)) h
    ((MetricBundle.AgreesAlong.refl FA.toMetricBundle).agreesAt (mem_univ _))
    (.of_forall fun z => by simp)
  simpa using h1

/-- **The union of two webs in a sum.**  The cylinders over the orbifolds `A`, `B` and that of the
Hopf link are glued along the boundaries of tubes about the circles at the time zero.  Then the
union `N` of one half of `A` and one half of `B` divides the result. -/
theorem exists_sumNeck [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    (he : ∀ b, (e b).source = {p | |tubeHeight b p| < 1} ∧
      F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle (e b) ∧
      (∀ p ∈ (e b).source, tubeHeight b (e b p) = -tubeHeight b p ∧ e b (e b p) = p ∧
        (0 < (e b p).1 ↔ p.1 < 0)) ∧
      ∀ t z u, |t| ≤ exp (bif b then u else -u) → e b (t, hopfCollar (z, u)) =
        (-(exp (bif b then -2 * u else 2 * u) * t), hopfCollar (z, -u)))
    -- the halves
    {a : A ≃ₜ ThreeSphere} {b : B ≃ₜ ThreeSphere} {d : N ≃ₜ ThreeSphere}
    (hA₀ : ∀ x, -ε < torusHeight (a x) → FA.AgreesAt F₀.toMetricBundle a x)
    (hA : ∀ x, torusHeight (a x) < ε → FA.AgreesAt F.toMetricBundle (fun x => d.symm (a x)) x)
    (hB : ∀ x, -ε < torusHeight (b x) → FB.AgreesAt F.toMetricBundle (fun x => d.symm (b x)) x)
    -- the sum
    {jA : OpenPartialHomeomorph (ℝ × A) M} {jB : OpenPartialHomeomorph (ℝ × B) M}
    {jE : OpenPartialHomeomorph (ℝ × ThreeSphere) M} (hα : 0 < α) (hαβ : α < β) (hβ : β < ε)
    (hε : ε < 1) (hjA : jA.source = {p | tubeHeight false (p.1, a p.2) < -α})
    (hjB : jB.source = {p | tubeHeight true (p.1, b p.2) < -α})
    (hjE : jE.source = {p | ∀ b, tubeHeight b p < β})
    (hGA : FA.cylinder.AgreesAlong G.toMetricBundle jA)
    (hGB : FB.cylinder.AgreesAlong G.toMetricBundle jB)
    (hGE : F₀.cylinder.AgreesAlong G.toMetricBundle jE)
    (hAE : ∀ p ∈ jA.source, ∀ q ∈ jE.source, jA p = jE q ↔
      -β < tubeHeight false (p.1, a p.2) ∧ e false (p.1, a p.2) = q)
    (hBE : ∀ p ∈ jB.source, ∀ q ∈ jE.source, jB p = jE q ↔
      -β < tubeHeight true (p.1, b p.2) ∧ e true (p.1, b p.2) = q)
    (hAB : Disjoint jA.target jB.target) (hM : jA.target ∪ jE.target ∪ jB.target = univ) :
    ∃ (D : OpenPartialHomeomorph (ℝ × N) M) (W W' : Set M),
      F.cylinder.AgreesAlong G.toMetricBundle D ∧
      IsCut (fun _ : Unit => D) (fun _ : Empty => D) W W' ∧
      -- the ends
      (∀ p ∈ jA.source, (p.1 ≤ -1 → jA p ∈ W \ D.target) ∧ (1 ≤ p.1 → jA p ∈ W' \ D.target)) ∧
      (∀ p ∈ jB.source, (p.1 ≤ -1 → jB p ∈ W \ D.target) ∧ (1 ≤ p.1 → jB p ∈ W' \ D.target)) ∧
      ∀ p ∈ jE.source, (p.1 ≤ -1 → jE p ∈ W' \ D.target) ∧ (1 ≤ p.1 → jE p ∈ W \ D.target) := by
  have hβ1 := hβ.trans hε
  obtain ⟨η, P, hη, hη1, hP, hPF, hP1, hP2, hP3, hP4⟩ := exists_bridge h₀
    (fun b => ⟨(he b).1, (he b).2.1, (he b).2.2.2⟩) hα hβ1
  have hPE {p} (hp : p ∈ P.source) := apply_mem_source hP (fun p hp => (hP1 p hp).2.2) hjE hp
  have hA' : IsSide torusHeight a jA jE P α β := isSide (b := false) (he _).1 (he _).2.2.1 hP
    (fun p hp => (hP1 p hp).2.2) (hP2 _) (hP3 _) hα hβ1 hjA hjE hAE
  have hB' : IsSide (fun x => -torusHeight x) b jB jE P α β := isSide (b := true) (he _).1
    (he _).2.2.1 hP (fun p hp => (hP1 p hp).2.2) (hP2 _) (hP3 _) hα hβ1 hjB hjE hBE
  obtain ⟨σ, hσ, hσA, hσB, hσE⟩ := exists_sign hA' hB' hAB hM
  obtain ⟨f, hfA, hfB, hfE, hft, hfi⟩ := exists_map hA' hB' hAB hM hα hαβ hP fun p hp => hPE hp
  have hηs {s : ℝ} (hs : s ∈ Ioo (-1) 1) : |η * s| < η := by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_lt.2 hs)
  have hFA (x : N) (hx : torusHeight (d x) < ε) := agreesAt_symm (hA (a.symm (d x)) (by simpa))
  have hF₀ (x : N) (hx : |torusHeight (d x)| < ε) : F.AgreesAt F₀.toMetricBundle d x := by
    have h1 := (hA₀ (a.symm (d x)) (by simpa using (abs_lt.1 hx).1)).comp
      (a := fun x => a.symm (d x)) (w := x) (hFA x (abs_lt.1 hx).2)
    exact h1.congr (.of_forall fun z => by simp)
  have : Nonempty N := ⟨d.symm (hopfCollar ((1, 1), 0))⟩
  obtain ⟨D, hDs, hD, hDF⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    (F' := F.cylinder.toMetricBundle) (F := G.toMetricBundle) (f := fun p => f (η * p.1, d p.2))
    (isOpen_Ioo.prod isOpen_univ (s := Ioo (-1 : ℝ) 1)) (fun p hp q hq h => by
      have h1 := hfi (hηs hp.1) (hηs hq.1) h
      exact Prod.ext (mul_left_cancel₀ hη.ne' (congrArg Prod.fst h1))
        (d.injective (congrArg Prod.snd h1))) fun p hp => by
      have hcont : Continuous fun p : ℝ × N => torusHeight (d p.2) :=
        continuous_torusHeight.comp (d.continuous.comp continuous_snd)
      by_cases h1 : torusHeight (d p.2) < -α
      · refine agreesAt_mul hη hGA (hFA p.2 (by linarith)) (hA'.mem_source _ h1) ?_
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h1] with q hq using hfA _ hq
      by_cases h2 : α < torusHeight (d p.2)
      · refine agreesAt_mul hη hGB (agreesAt_symm (hB (b.symm (d p.2)) ?_))
          (hB'.mem_source _ (neg_lt_neg h2)) ?_
        · rw [b.apply_symm_apply]
          linarith
        · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h2] with q hq using hfB _ hq
      · have h3 := (abs_le.2 ⟨not_lt.1 h1, not_lt.1 h2⟩).trans_lt hαβ
        have h4 := hP.ge (show (η * p.1, d p.2) ∈ _ from ⟨hηs hp.1, h3⟩)
        refine agreesAt_mul hη (hPF.trans hGE) (hF₀ p.2 (h3.trans hβ)) ⟨h4, hPE h4⟩ ?_
        filter_upwards [(isOpen_lt hcont.abs continuous_const).mem_nhds h3,
          (isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1] with q hq hq'
          using hfE _ (hP.ge ⟨hηs hq', hq⟩)
  have hσD {p : ℝ × N} (hp : p.1 ∈ Ioo (-1) 1) : σ (D p) = SignType.sign p.1 := by
    have h0 : SignType.sign (η * p.1) = SignType.sign p.1 := by rw [sign_mul, sign_pos hη, one_mul]
    rw [hD, ← h0]
    by_cases h1 : torusHeight (d p.2) < -α
    · rw [hfA (_, _) h1, ← hσA _ (hA'.mem_source _ h1)]
    by_cases h2 : α < torusHeight (d p.2)
    · rw [hfB (_, _) h2, ← hσB _ (hB'.mem_source _ (neg_lt_neg h2))]
    · have h3 := hP.ge (show (η * p.1, d p.2) ∈ _ from
        ⟨hηs hp, (abs_le.2 ⟨not_lt.1 h1, not_lt.1 h2⟩).trans_lt hαβ⟩)
      rw [hfE _ h3, ← hσE _ (hPE h3), Left.sign_neg, (hP1 _ h3).2.1, neg_neg]
  have hDt {z : M} (hz : z ∈ D.target) : ∃ q : ℝ × ThreeSphere, |q.1| < η ∧ f q = z := by
    obtain ⟨q, hq, rfl⟩ := D.image_source_eq_target.ge hz
    exact ⟨(η * q.1, d q.2), hηs (hDs.le hq).1, (hD q).symm⟩
  have hend {z : M} {t : ℝ} (h : z ∈ D.target → |t| < 1) (h' : SignType.sign t = σ z) :
      (t ≤ -1 → z ∈ {z | σ z = -1} \ D.target) ∧ (1 ≤ t → z ∈ {z | σ z = 1} \ D.target) :=
    ⟨fun h1 => ⟨h'.symm.trans (sign_neg (by linarith)), fun h2 => (abs_lt.1 (h h2)).1.not_ge h1⟩,
      fun h1 => ⟨h'.symm.trans (sign_pos (by linarith)), fun h2 => (abs_lt.1 (h h2)).2.not_ge h1⟩⟩
  have hzero (b) (x : ThreeSphere) :
      tubeHeight b (0, x) = bif b then -torusHeight x else torusHeight x :=
    tubeHeight_eq (by simp)
  have h01 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine ⟨D, {z | σ z = -1}, {z | σ z = 1}, hDF, ⟨hσ _ (by decide), hσ _ (by decide),
    disjoint_left.2 fun z hz hz' => by simpa using hz.symm.trans hz', ?_, fun _ => hDs,
    fun k => k.elim, fun _ t y h1 h2 => (hσD ⟨h1, h2.trans one_pos⟩).trans (sign_neg h2),
    fun _ t y h1 h2 => (hσD ⟨(neg_lt_zero.2 one_pos).trans h1, h2⟩).trans (sign_pos h1),
    fun k => k.elim, fun k => k.elim⟩, fun p hp => hend (fun h => ?_) (hσA p hp),
    fun p hp => hend (fun h => ?_) (hσB p hp), fun p hp => ?_⟩
  · rw [iUnion_const, iUnion_of_empty, union_empty]
    ext z
    have h1 : z ∈ ({z | σ z = -1} ∪ {z | σ z = 1})ᶜ ↔ σ z = 0 := by
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq]
      cases σ z <;> decide
    rw [h1]
    refine ⟨fun hz => ?_, ?_⟩
    · rcases hM.ge (mem_univ z) with (h | h) | h
      · obtain ⟨⟨t, x⟩, hp, rfl⟩ := jA.image_source_eq_target.ge h
        obtain rfl : t = 0 := sign_eq_zero_iff.1 ((hσA _ hp).trans hz)
        have h2 : tubeHeight false (0, a x) < -α := (hjA.le hp :)
        rw [hzero, cond_false] at h2
        exact ⟨d.symm (a x), (hD _).trans (by simp [hfA, h2])⟩
      · obtain ⟨⟨t, x⟩, hp, rfl⟩ := jE.image_source_eq_target.ge h
        obtain rfl : t = 0 := neg_eq_zero.1 (sign_eq_zero_iff.1 ((hσE _ hp).trans hz))
        have h2 (b) : tubeHeight b (0, x) < β := (hjE.le hp :) b
        simp only [hzero] at h2
        obtain ⟨y, hy, h3⟩ := hP4 x (abs_lt.2 ⟨neg_lt.1 (h2 true), h2 false⟩)
        have h4 := hP.ge (show ((0 : ℝ), y) ∈ _ from ⟨abs_zero.trans_lt hη, hy⟩)
        exact ⟨d.symm y, (hD _).trans (by simp [hfE _ h4, h3])⟩
      · obtain ⟨⟨t, x⟩, hp, rfl⟩ := jB.image_source_eq_target.ge h
        obtain rfl : t = 0 := sign_eq_zero_iff.1 ((hσB _ hp).trans hz)
        have h2 : tubeHeight true (0, b x) < -α := (hjB.le hp :)
        rw [hzero, cond_true, neg_lt_neg_iff] at h2
        exact ⟨d.symm (b x), (hD _).trans (by simp [hfB, h2])⟩
    · rintro ⟨y, rfl⟩
      exact (hσD h01).trans sign_zero
  · obtain ⟨q, hq, h1⟩ := hDt h
    have h2 := (hft q hq).1 (h1 ▸ jA.map_source hp)
    rw [← jA.injOn (hA'.mem_source _ h2) hp ((hfA _ h2).symm.trans h1)]
    exact hq.trans hη1
  · obtain ⟨q, hq, h1⟩ := hDt h
    have h2 := (hft q hq).2.1 (h1 ▸ jB.map_source hp)
    rw [← jB.injOn (hB'.mem_source _ (neg_lt_neg h2)) hp ((hfB _ h2).symm.trans h1)]
    exact hq.trans hη1
  · have h3 := hend (z := jE p) (t := -p.1) (fun h => ?_) (hσE p hp)
    · exact ⟨fun h => h3.2 (le_neg.1 h), fun h => h3.1 (neg_le_neg h)⟩
    obtain ⟨q, hq, h1⟩ := hDt h
    have h2 := hP.ge ⟨hq, (hft q hq).2.2 (h1 ▸ jE.map_source hp)⟩
    rw [abs_neg, ← jE.injOn (hPE h2) hp ((hfE _ h2).symm.trans h1)]
    exact (hP1 _ h2).1

end FurtherProofs.WebHomology
