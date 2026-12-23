/-
The relations of the framed skein over the pieces of a manifold.
-/
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.LinkParts
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.SameBands.Directed

/-!
# The relations of the framed skein over the pieces of a manifold

Let open sets partition an oriented three-manifold.  Each relation of the framed skein is one of
links in a single piece, beside links in the other pieces which do not change.

## Main results

* `Homfly.IsFramedSkeinTriple.exists_part`: skein triples.
* `Skein.IsFramingTwistAt.exists_part`: twists of the framing.
* `Skein.IsOrientedBall.exists_part`: trivial circles.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Opens M} {n m k l : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M}
  {c : Fin k → ℝ × ℝ → V} {c' : Fin l → ℝ × ℝ → V}

omit [ChartedSpace H M] in
/-- The image of a map with values in an open set, seen in this set. -/
theorem image_corestrict {X : Type*} {φ : X → M} (h : ∀ x, φ x ∈ V) (A : Set X) :
    (fun x => (⟨φ x, h x⟩ : V)) '' A = Subtype.val ⁻¹' (φ '' A) := by
  ext y
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩⟩

/-- A coordinate ball with values in an open set is one of this set. -/
theorem IsOrientedBall.corestrict [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) (h : ∀ x, φ x ∈ V) :
    IsOrientedBall (o.restrictOpens V) fun x => (⟨φ x, h x⟩ : V) := by
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ fun x => (⟨φ x, h x⟩ : V) :=
    (ContMDiff.subtypeVal_comp_iff V _).1 hφ.1
  exact ⟨hs, fun x => preservesAt_restrictOpens_of_comp (hs.mdifferentiableAt (by simp)) (hφ.2.1 x),
    fun x hx y hy e => hφ.2.2 hx hy (congrArg Subtype.val e)⟩

/-- The part of a family of bands covers the part of its set. -/
theorem IsPart.bandSet_eq (h : IsPart V b c) : bandSet c = Subtype.val ⁻¹' bandSet b := by
  obtain ⟨e, -, hc, hmem⟩ := h
  ext x
  constructor
  · rintro ⟨a, s, t, ht, rfl⟩
    exact ⟨e a, s, t, ht, (hc a _).symm⟩
  · rintro ⟨i, s, t, ht, h⟩
    obtain ⟨a, rfl⟩ := hmem i (s, t) (h ▸ x.2)
    exact ⟨a, s, t, ht, Subtype.ext ((hc a _).trans h)⟩

/-- The parts of bands run along each other where the bands do. -/
theorem IsPart.runsAlong {U : Set M} (h : IsPart V b c) (h' : IsPart V b' c')
    (hr : Homfly.RunsAlong U b b') : Homfly.RunsAlong (Subtype.val ⁻¹' U) c c' := by
  obtain ⟨e, -, hc, -⟩ := h
  obtain ⟨e', -, hc', hmem'⟩ := h'
  intro a s hs
  obtain ⟨j, ε, ρ, hε, hρ, hρe⟩ := hr (e a) s fun h => hs (by rwa [mem_preimage, hc])
  obtain ⟨a', rfl⟩ := hmem' j (ρ s, 0) (by
    rw [hρe s ⟨by linarith, by linarith⟩, ← hc]
    exact (c a _).2)
  exact ⟨a', ε, ρ, hε, hρ, fun u hu => Subtype.ext (by rw [hc, hc', hρe u hu])⟩

/-- Inside the standard ball the twisted strip is not the flat one. -/
theorem image_flatStrip_ne_image_twistedStrip :
    flatStrip '' stripDomain ∩ standardBall ≠ twistedStrip '' stripDomain ∩ standardBall := by
  intro h
  have hc : Continuous twistAngle :=
    continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show Real.pi / 2 ∈ Icc (twistAngle (-1)) (twistAngle 1) by
      have h0 : twistAngle (-1) = 0 := by simp [twistAngle]
      have h1 : twistAngle 1 = 2 * Real.pi := by norm_num [twistAngle]
      rw [h0, h1]
      constructor <;> linarith [Real.pi_pos])
  have h1 : twistedStrip (t, 1) ∈ flatStrip '' stripDomain ∩ standardBall := by
    rw [h]
    refine ⟨⟨(t, 1), by simp [stripDomain], rfl⟩, fun k => ?_⟩
    fin_cases k
    · simpa [twistedStrip] using abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp [twistedStrip, hta]
    · simp only [twistedStrip, hta]
      norm_num
  obtain ⟨⟨q, -, hq⟩, -⟩ := h1
  have h2 := congrFun (congrArg WithLp.ofLp hq) 2
  simp [twistedStrip, flatStrip, hta] at h2

variable {ι : Type*} {V : ι → Opens M}

omit [ChartedSpace H M] in
/-- A family of bands and the same with one band replaced have the same part where both bands are
not. -/
theorem IsPart.update {V : Opens M} {c : Fin k → ℝ × ℝ → V} (h : IsPart V b c) {j : Fin n}
    {a : ℝ × ℝ → M} (ha : ∀ p, a p ∉ V) (hb : ∀ p, b j p ∉ V) :
    IsPart V (Function.update b j a) c := by
  obtain ⟨e, he, hc, hmem⟩ := h
  refine ⟨e, he, fun x p => ?_, fun i p hi => ?_⟩
  · rw [update_of_ne, hc]
    rintro rfl
    exact hb p (hc x p ▸ (c x p).2)
  · rcases eq_or_ne i j with rfl | hij
    · rw [update_self] at hi
      exact absurd hi (ha p)
    · rw [update_of_ne hij] at hi
      exact hmem i p hi

/-- A twist of the framing is one of a link in a single piece; the parts over the other pieces
agree. -/
theorem IsFramingTwistAt.exists_part [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
    (hV : ∀ x, ∃! i, x ∈ V i) {j : Fin n} {a : ℝ × ℝ → M} (h : IsFramingTwistAt o b j a)
    (hb : IsBandFamily I b) (hb' : IsBandFamily I (Function.update b j a)) :
    ∃ (i₀ : ι) (k : ℕ) (c : Fin k → ℝ × ℝ → V i₀) (j' : Fin k) (a' : ℝ × ℝ → V i₀),
      b j 0 ∈ V i₀ ∧ IsFramingTwistAt (o.restrictOpens (V i₀)) c j' a' ∧ IsPart (V i₀) b c ∧
      IsPart (V i₀) (Function.update b j a) (Function.update c j' a') ∧
      ∀ i ≠ i₀, ∀ hi : IsClosed (V i : Set M),
        OrientedLinkClass.part (V i) hi (.mk _ hb') =
          OrientedLinkClass.part (V i) hi (.mk b hb) := by
  have hcl := isClosed_of_existsUnique_mem hV
  obtain ⟨-, -, ⟨ρ, hρ, hcore⟩, L, L', hL, hL', φ, hφ,
    ⟨l, d, hd, hLd, i₁, t₁, c₁, e₁, hc₁, he₁, hw⟩, h1, h2, h3⟩ := h
  obtain ⟨i₀, hi₀, -⟩ := hV (b j 0)
  have hbV : ∀ p, b j p ∈ V i₀ :=
    forall_mem_of_isClopen (hb.1 j).continuous ⟨hcl i₀, (V i₀).isOpen⟩ hi₀
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ a := by simpa using hb'.1 j
  have haV : ∀ p, a p ∈ V i₀ := forall_mem_of_isClopen ha.continuous ⟨hcl i₀, (V i₀).isOpen⟩
    (x₀ := (0, 0)) (by rw [SetLike.mem_coe, hcore]; exact hbV _)
  have hupd : ∀ i ≠ i₀, ∀ {k : ℕ} {c : Fin k → ℝ × ℝ → V i}, IsPart (V i) b c →
      IsPart (V i) (Function.update b j a) c := fun i hi _ _ hc =>
    hc.update (fun p hp => hi ((hV _).unique hp (haV p))) fun p hp => hi ((hV _).unique hp (hbV p))
  -- the ball lies in the piece of the twisted band
  have hφV : ∀ x, φ x ∈ V i₀ := by
    obtain ⟨i, hi, -⟩ := hV (φ 0)
    have hφi : ∀ x, φ x ∈ V i :=
      forall_mem_of_isClopen hφ.1.continuous ⟨hcl i, (V i).isOpen⟩ hi
    by_cases hne : i = i₀
    · exact hne ▸ hφi
    obtain ⟨k, c, hc⟩ := hb.exists_isPart (hcl i)
    have h4 : (Subtype.val : V i → M) ⁻¹' L = Subtype.val ⁻¹' (L' : Set M) := by
      rw [hL, hL', ← hc.bandSet_eq, ← (hupd i hne hc).bandSet_eq]
    have h5 : φ '' (flatStrip '' stripDomain ∩ standardBall) =
        φ '' (twistedStrip '' stripDomain ∩ standardBall) := by
      rw [← h1, ← h2]
      ext x
      refine and_congr_left ?_
      rintro ⟨y, -, rfl⟩
      exact Set.ext_iff.1 h4 ⟨φ y, hφi y⟩
    exact absurd ((hφ.2.2.image_eq_image_iff inter_subset_right inter_subset_right).1 h5)
      image_flatStrip_ne_image_twistedStrip
  obtain ⟨k, c, hc⟩ := hb.exists_isPart (hcl i₀)
  obtain ⟨l', d', hd'⟩ := hd.exists_isPart (hcl i₀)
  obtain ⟨e, he, hce, hmem⟩ := id hc
  obtain ⟨f, hf, hdf, hmemf⟩ := id hd'
  obtain ⟨j', rfl⟩ := hmem j 0 hi₀
  have hc' : IsPart (V i₀) (Function.update b (e j') a)
      (Function.update c j' fun p => ⟨a p, haV p⟩) := by
    refine ⟨e, he, fun x p => ?_, fun i p hi => ?_⟩
    · rcases eq_or_ne x j' with rfl | hx
      · rw [update_self, update_self]
      · rw [update_of_ne hx, update_of_ne (he.ne hx), hce]
    · rcases eq_or_ne i (e j') with rfl | hi'
      · exact ⟨j', rfl⟩
      · rw [update_of_ne hi'] at hi
        exact hmem i p hi
  refine ⟨i₀, k, c, j', fun p => ⟨a p, haV p⟩, hi₀, ⟨hc.isBandFamily hb, hc'.isBandFamily hb',
    ⟨ρ, hρ, fun s => Subtype.ext ((hcore s).trans (hce j' _).symm)⟩,
    ⟨_, _, _, hc.isBandFamily hb, rfl⟩, ⟨_, _, _, hc'.isBandFamily hb', rfl⟩, rfl, rfl, _,
    hφ.corestrict hφV, ⟨l', d', hd'.isBandFamily hd, ?_, ?_⟩, ?_, ?_, ?_⟩, hc, hc',
    fun i hi hi' => ?_⟩
  · exact hc.bandSet_eq.trans (by rw [← hL, hLd, hd'.bandSet_eq])
  · have m0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
    have m0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    obtain ⟨x, rfl⟩ := hmemf i₁ (t₁ + c₁ * 0, e₁ * 0) (hw 0 m0 0 m0' ▸ hφV _)
    exact ⟨x, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs => Subtype.ext ((hdf x _).trans (hw t ht s hs))⟩
  · refine (congrArg (· ∩ _) hc.bandSet_eq).trans ?_
    rw [image_corestrict, image_corestrict, ← preimage_inter, ← hL, h1]
  · refine (congrArg (· ∩ _) hc'.bandSet_eq).trans ?_
    rw [image_corestrict, image_corestrict, ← preimage_inter, ← hL', h2]
  · refine (congrArg (· \ _) hc.bandSet_eq).trans
      (Eq.trans ?_ (congrArg (· \ _) hc'.bandSet_eq).symm)
    rw [image_corestrict, ← preimage_sdiff, ← preimage_sdiff, ← hL, ← hL', h3]
  · obtain ⟨k', c', hc'⟩ := hb.exists_isPart hi'
    rw [OrientedLinkClass.part_mk hb hi' hc', OrientedLinkClass.part_mk hb' hi' (hupd i hi hc')]

/-- A trivial circle beside a link is one in a single piece; the parts over the other pieces
agree. -/
theorem IsOrientedBall.exists_part [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hV : ∀ x, ∃! i, x ∈ V i) {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) (hb : IsBandFamily I b)
    (hb' : IsBandFamily I (Fin.append b (Homfly.circleBand φ))) :
    ∃ (i₀ : ι) (k : ℕ) (c : Fin k → ℝ × ℝ → V i₀) (φ' : EuclideanSpace ℝ (Fin 3) → V i₀),
      φ 0 ∈ V i₀ ∧ IsOrientedBall (o.restrictOpens (V i₀)) φ' ∧
      Disjoint (φ' '' standardBall) (bandSet c) ∧ IsPart (V i₀) b c ∧
      IsPart (V i₀) (Fin.append b (Homfly.circleBand φ)) (Fin.append c (Homfly.circleBand φ')) ∧
      ∀ i ≠ i₀, ∀ hi : IsClosed (V i : Set M),
        OrientedLinkClass.part (V i) hi (.mk _ hb') =
          OrientedLinkClass.part (V i) hi (.mk b hb) := by
  have hcl := isClosed_of_existsUnique_mem hV
  obtain ⟨i₀, hi₀, -⟩ := hV (φ 0)
  have hφV : ∀ x, φ x ∈ V i₀ :=
    forall_mem_of_isClopen hφ.1.continuous ⟨hcl i₀, (V i₀).isOpen⟩ hi₀
  obtain ⟨k, c, hc⟩ := hb.exists_isPart (hcl i₀)
  refine ⟨i₀, k, c, _, hi₀, hφ.corestrict hφV, ?_, hc, ?_, fun i hi hi' => ?_⟩
  · rw [image_corestrict, hc.bandSet_eq]
    exact hd.preimage _
  · obtain ⟨e, he, hce, hmem⟩ := hc
    refine ⟨Fin.append (Fin.castAdd 1 ∘ e) (Fin.natAdd n), ?_, fun x p => ?_, fun x p hx => ?_⟩
    · exact Fin.append_injective_iff.2 ⟨(Fin.castAdd_injective n 1).comp he,
        Fin.natAdd_injective 1 n,
        fun i x h => by simpa using (congrArg Fin.val h).symm.trans_lt (e i).2⟩
    · induction x using Fin.addCases with
      | left x => simpa using hce x p
      | right x => simp [Homfly.circleBand]
    · induction x using Fin.addCases with
      | left x =>
        rw [Fin.append_left] at hx
        obtain ⟨a, rfl⟩ := hmem x p hx
        exact ⟨Fin.castAdd 1 a, by simp⟩
      | right x => exact ⟨Fin.natAdd k x, by simp⟩
  · obtain ⟨k', c', hc'⟩ := hb.exists_isPart hi'
    rw [OrientedLinkClass.part_mk hb hi' hc', OrientedLinkClass.part_mk hb' hi' (c := c')]
    obtain ⟨e, he, hce, hmem⟩ := hc'
    refine ⟨Fin.castAdd 1 ∘ e, (Fin.castAdd_injective n 1).comp he, fun x p => ?_, fun x p hx => ?_⟩
    · simpa using hce x p
    · induction x using Fin.addCases with
      | left x =>
        rw [Fin.append_left] at hx
        obtain ⟨a, rfl⟩ := hmem x p hx
        exact ⟨a, rfl⟩
      | right x =>
        rw [Fin.append_right] at hx
        exact absurd ((hV _).unique hx (hφV _)) hi

end Skein

namespace Homfly

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : Type*} {V : ι → Opens M} {n m : ℕ}
  {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M}

/-- A skein triple is one of links in a single piece; the parts over the other pieces agree. -/
theorem IsFramedSkeinTriple.exists_part [T2Space M] (hV : ∀ x, ∃! i, x ∈ V i)
    (h : IsFramedSkeinTriple o bp bm bz) (hp : IsBandFamily I bp) (hm : IsBandFamily I bm)
    (hz : IsBandFamily I bz) :
    ∃ (i₀ : ι) (k l : ℕ) (cp cm : Fin k → ℝ × ℝ → V i₀) (cz : Fin l → ℝ × ℝ → V i₀),
      IsFramedSkeinTriple (o.restrictOpens (V i₀)) cp cm cz ∧ IsPart (V i₀) bp cp ∧
      IsPart (V i₀) bm cm ∧ IsPart (V i₀) bz cz ∧ ∀ i ≠ i₀, ∀ hi : IsClosed (V i : Set M),
        OrientedLinkClass.part (V i) hi (.mk bm hm) = OrientedLinkClass.part (V i) hi (.mk bp hp) ∧
        OrientedLinkClass.part (V i) hi (.mk bz hz) =
          OrientedLinkClass.part (V i) hi (.mk bp hp) := by
  have hcl := isClosed_of_existsUnique_mem hV
  obtain ⟨φ, hφ, -, -, -, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hw₁⟩, ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hw₂⟩, hinter,
    hout, hzin, hzout, hr, hr'⟩ := h
  obtain ⟨i₀, hi₀, -⟩ := hV (φ 0)
  have hφV : ∀ x, φ x ∈ V i₀ :=
    forall_mem_of_isClopen hφ.1.continuous ⟨hcl i₀, (V i₀).isOpen⟩ hi₀
  have hall : ∀ {N : ℕ} {b : Fin N → ℝ × ℝ → M} (hb : IsBandFamily I b) i j p q, b j p ∈ V i →
      b j q ∈ V i := fun hb i j p q h =>
    forall_mem_of_isClopen (hb.1 j).continuous ⟨hcl i, (V i).isOpen⟩ h q
  -- the two links have the same bands in each piece
  have hsame : ∀ j, bp j 0 ∉ φ '' standardBall ∨ ∃ p, bp j p ∈ V i₀ ∧ bm j p ∈ V i₀ := by
    intro j
    by_contra! hj
    have h1 : bp j 0 ∈ φ '' (crossingTangle ∩ standardBall) :=
      hinter ▸ ⟨⟨j, 0, 0, by simp, rfl⟩, hj.1⟩
    rw [crossingTangle_inter_standardBall] at h1
    obtain ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, h2⟩ := h1
    · obtain ⟨h3, h4⟩ := hw₁ t ht s hs
      obtain ⟨rfl, -⟩ := hp.2.2.2.1 i₁ j _ _ 0 0 (by
        rw [abs_mul, he₁, one_mul]; exact abs_le.2 hs) (by simp) (h3.trans h2)
      exact hj.2 _ (h3 ▸ hφV _) (h4 ▸ hφV _)
    · obtain ⟨h3, h4⟩ := hw₂ t ht s hs
      obtain ⟨rfl, -⟩ := hp.2.2.2.1 i₂ j _ _ 0 0 (by
        rw [abs_mul, he₂, one_mul]; exact abs_le.2 hs) (by simp) (h3.trans h2)
      exact hj.2 _ (h3 ▸ hφV _) (h4 ▸ hφV _)
  have hiff : ∀ i j p q, bp j p ∈ V i ↔ bm j q ∈ V i := by
    intro i j p q
    rcases hsame j with h0 | ⟨p₀, h1, h2⟩
    · have h3 : bm j 0 = bp j 0 := hout j 0 0 (by simp) h0
      exact ⟨fun h => hall hm i j 0 q (h3 ▸ hall hp i j p 0 h), fun h => hall hp i j 0 p
        (h3 ▸ hall hm i j q 0 h)⟩
    · exact ⟨fun h => hall hm i j p₀ q ((hV _).unique (hall hp i j p p₀ h) h1 ▸ h2), fun h =>
        hall hp i j p₀ p ((hV _).unique (hall hm i j q p₀ h) h2 ▸ h1)⟩
  refine ⟨i₀, ?_⟩
  obtain ⟨k, cp, hcp⟩ := hp.exists_isPart (hcl i₀)
  obtain ⟨l, cz, hcz⟩ := hz.exists_isPart (hcl i₀)
  obtain ⟨e, he, hce, hmem⟩ := id hcp
  have hin : ∀ a p, bm (e a) p ∈ V i₀ := fun a p =>
    (hiff i₀ (e a) p p).1 (by rw [← hce]; exact (cp a p).2)
  have hcm : IsPart (V i₀) bm fun a p => ⟨bm (e a) p, hin a p⟩ :=
    ⟨e, he, fun _ _ => rfl, fun j p hj => hmem j p ((hiff i₀ j p p).2 hj)⟩
  have m0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨k, l, cp, _, cz, ⟨_, hφ.corestrict hφV, hcp.isBandFamily hp, hcm.isBandFamily hm,
    hcz.isBandFamily hz, ?_, ?_, ?_, fun a s t ht h => Subtype.ext ?_, ?_, ?_, ?_, ?_⟩, hcp, hcm,
    hcz, fun i hi hi' => ?_⟩
  · obtain ⟨a, rfl⟩ := hmem i₁ (t₁ + c₁ * 0, e₁ * 0) ((hw₁ 0 m0 0 m0').1 ▸ hφV _)
    exact ⟨a, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs =>
      ⟨Subtype.ext ((hce a _).trans (hw₁ t ht s hs).1), Subtype.ext (hw₁ t ht s hs).2⟩⟩
  · obtain ⟨a, rfl⟩ := hmem i₂ (t₂ + c₂ * 0, e₂ * 0) ((hw₂ 0 m0 0 m0').1 ▸ hφV _)
    exact ⟨a, t₂, c₂, e₂, hc₂, he₂, fun t ht s hs =>
      ⟨Subtype.ext ((hce a _).trans (hw₂ t ht s hs).1), Subtype.ext (hw₂ t ht s hs).2⟩⟩
  · rw [hcp.bandSet_eq, image_corestrict, image_corestrict, ← preimage_inter, hinter]
  · rw [image_corestrict, mem_preimage, hce] at h
    exact (hout (e a) s t ht h).trans (hce a _).symm
  · rw [hcz.bandSet_eq, image_corestrict, image_corestrict, ← preimage_inter, hzin]
  · rw [hcz.bandSet_eq, hcp.bandSet_eq, image_corestrict, ← preimage_sdiff, ← preimage_sdiff, hzout]
  · rw [image_corestrict]
    exact hcp.runsAlong hcz hr
  · rw [image_corestrict]
    exact hcz.runsAlong hcp hr'
  -- the other pieces
  have hno : ∀ x ∈ V i, x ∉ φ '' standardBall := by
    rintro _ hx ⟨x, -, rfl⟩
    exact hi ((hV _).unique hx (hφV x))
  have hno' : (Subtype.val : V i → M) ⁻¹' (φ '' standardBall) = ∅ :=
    eq_empty_of_forall_notMem fun x => hno x x.2
  obtain ⟨k', c, hc⟩ := hp.exists_isPart hi'
  obtain ⟨l', c', hc'⟩ := hz.exists_isPart hi'
  obtain ⟨f, hf, hcf, hmemf⟩ := id hc
  have hinf : ∀ a p, bm (f a) p ∈ V i := fun a p =>
    (hiff i (f a) p p).1 (by rw [← hcf]; exact (c a p).2)
  have hcm' : IsPart (V i) bm fun a p => ⟨bm (f a) p, hinf a p⟩ :=
    ⟨f, hf, fun _ _ => rfl, fun j p hj => hmemf j p ((hiff i j p p).2 hj)⟩
  rw [OrientedLinkClass.part_mk hp hi' hc, OrientedLinkClass.part_mk hm hi' hcm',
    OrientedLinkClass.part_mk hz hi' hc']
  refine ⟨Quotient.sound (OrientedFramedLink.isotopic_of_eqOn_strip _ _ fun a s t ht =>
    Subtype.ext ?_), OrientedLinkClass.mk_eq_of_bandSet_eq (o.restrictOpens (V i)) hφ.finrank_eq _ _
      ?_ ?_ ?_⟩
  · rw [hcf]
    exact (hout (f a) s t ht (hno _ (by rw [← hcf]; exact (c a _).2))).symm
  · rw [hc.bandSet_eq, hc'.bandSet_eq]
    ext x
    have h1 := Set.ext_iff.1 hzout x
    simpa [hno x x.2] using h1
  · exact hno' ▸ hc'.runsAlong hc hr'
  · exact hno' ▸ hc.runsAlong hc' hr

end Homfly
