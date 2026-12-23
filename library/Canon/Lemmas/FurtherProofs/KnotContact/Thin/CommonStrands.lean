/-
Discs over the strands that two thin knots have in common.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.DiscStrands
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings

/-!
# Discs over common strands

If two thin knots, perhaps with different numbers of strands, follow the same strand over half of
the circle and a little beyond, then they have the same numbers of half turns there.  If they follow
the same two strands near opposite angles, then they have the same numbers of strips between the
long chords there.

## Main results

* `KnotContact.Thin.IsSliced.eventually_wordTotal_halfTurns_eq`: half turns.
* `KnotContact.Thin.IsSliced.eventually_wordTotal_strips_eq`: strips between long chords.
-/

open ComplementaryLemmas (lineWord)
open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

section

variable {n n' m : ℕ} {ρ : Equiv.Perm (Fin n)} {ρ' : Equiv.Perm (Fin n')} {r z : Fin n → ℝ → ℝ}
  {r' z' : Fin n' → ℝ → ℝ} {ε : ℝ}

/-- **Discs over common strands** with corresponding words are counted alike. -/
private theorem wordTotal_eq_of_isOver (h : IsConfLoop ρ r z) (hρ : ∀ i j, ρ.SameCycle i j)
    (h' : IsConfLoop ρ' r' z') (hρ' : ∀ i j, ρ'.SameCycle i j) (hε : 0 < ε) {K K' : SpaceKnot}
    (hK : IsKnot r z ε K) (hK' : IsKnot r' z' ε K')
    {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hcap : IsUniformCapping cap J₀) {J : Phase → Phase →L[ℝ] Phase}
    {C : ∀ c : ReebChord K, FramedCapping J c} {C' : ∀ c : ReebChord K', FramedCapping J c}
    (hC : ∀ c, (C c).toEndOperator = cap K c) (hC' : ∀ c, (C' c).toEndOperator = cap K' c)
    {N N' : ℝ → Space} {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
    {path : ∀ c : ReebChord K, FramedPath K N c} {path' : ∀ c : ReebChord K', FramedPath K' N' c}
    {U : Set Space} (hU : ∀ x ∈ U, ∃ i i' θ, point r z ε i θ = x ∧
      ∀ᶠ b in 𝓝 θ, point r z ε i b = point r' z' ε i' b)
    {c : ReebChord K} {c' : ReebChord K'} (hs : c'.start.1 = c.start.1)
    (hf : c'.finish.1 = c.finish.1) {w : List (ReebChord K)} {w' : List (ReebChord K')}
    (hw : List.Forall₂ (fun b b' => b.IsOver U ∧ b'.start.1 = b.start.1 ∧ b'.finish.1 = b.finish.1)
      w w') {P : ConeDisc K J → Prop} {P' : ConeDisc K' J → Prop}
    (hP : ∀ {a : ℝˣ} (h : RunsOver a U K K') D hD, P' (D.follow h hD) ↔ P D)
    (hO : ∀ D : ConeDisc K J, D.positive = c → P D → List.ofFn D.negative = w → D.IsOver U)
    (hO' : ∀ D : ConeDisc K' J, D.positive = c' → P' D → List.ofFn D.negative = w' →
      D.IsOver U)
    {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')}
    (hx : IsSumOverClasses (fun D => (D.positive = c ∧ D.IsRigid) ∧ P D) ConeDisc.IsSame
      (fun D s m => D.HasFramedSign C s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses (fun D => (D.positive = c' ∧ D.IsRigid) ∧ P' D) ConeDisc.IsSame
      (fun D s m => D.HasFramedSign C' s ∧ D.HasFramedWeight hN' path' m) lineWord x') :
    wordTotal w x = wordTotal w' x' := by
  obtain ⟨i₀, -⟩ := id hK
  obtain ⟨i₀', -⟩ := id hK'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i₀.pos
  have hn' : (0 : ℝ) < n' := Nat.cast_pos.2 i₀'.pos
  let a : ℝˣ := .mk0 (n / n') (by positivity)
  have ha : 0 < (a : ℝ) := div_pos hn hn'
  have hr : RunsOver a U K K' :=
    runsOver_of_eventually h h' hρ' hε hK hK' (div_mul_cancel₀ _ hn'.ne') hU
  have hr' : RunsOver a⁻¹ U K' K := by
    refine runsOver_of_eventually h' h hρ hε hK' hK ?_ fun x hx => ?_
    · rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_mul_cancel₀ _ hn.ne']
    · obtain ⟨i, i', θ, hi, hb⟩ := hU x hx
      exact ⟨i', i, θ, hb.self_of_nhds.symm.trans hi, hb.mono fun _ => Eq.symm⟩
  have huniq : Relator.BiUnique fun (b : ReebChord K) (b' : ReebChord K') =>
      b'.start.1 = b.start.1 ∧ b'.finish.1 = b.finish.1 :=
    ⟨fun _ _ _ h1 h2 => chord_ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2),
      fun _ _ _ h1 h2 => chord_ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)⟩
  have hw' := hw.imp fun _ _ => And.right
  obtain ⟨y, -, -, hy, -⟩ := hx.exists_add (fun D => List.ofFn D.negative = w)
    fun D E hDE => by rw [hDE.ofFn_negative_eq]
  obtain ⟨y', -, -, hy', -⟩ := hx'.exists_add (fun D => List.ofFn D.negative = w')
    fun D E hDE => by rw [hDE.ofFn_negative_eq]
  rw [wordTotal_eq_of_forall_iff (fun D hD => (and_iff_left hD).symm) hx hy,
    wordTotal_eq_of_forall_iff (fun D hD => (and_iff_left hD).symm) hx' hy']
  refine RunsOver.wordTotal_eq ha hr hr' (fun c hc => ?_)
    (hw.imp fun b b' hb => ⟨hb.1, chord_ext hb.2.1.symm hb.2.2.symm⟩)
    (fun D hD => hO D hD.1.1.1 hD.1.2 hD.2) (fun D hD => hO' D hD.1.1.1 hD.1.2 hD.2)
    (fun D hD => ?_) hy hy'
  · rw [hC, hC']
    exact hcap.speed ha (c.jet_follow hr hc)
  · have h1 : (D.follow hr hD).positive = c' ↔ D.positive = c :=
      ⟨fun e => huniq.1 (e ▸ ⟨rfl, rfl⟩) ⟨hs, hf⟩, fun e => huniq.2 ⟨rfl, rfl⟩ (e ▸ ⟨hs, hf⟩)⟩
    have h2 : List.ofFn (D.follow hr hD).negative = w' ↔ List.ofFn D.negative = w := by
      have h3 : List.Forall₂ (fun (b : ReebChord K) (b' : ReebChord K') =>
          b'.start.1 = b.start.1 ∧ b'.finish.1 = b.finish.1) (List.ofFn D.negative)
          (List.ofFn (D.follow hr hD).negative) := by
        refine List.forall₂_iff_get.2 ⟨by simp only [List.length_ofFn]; rfl, fun i h₁ h₂ => ?_⟩
        simp only [List.get_ofFn]
        exact ⟨rfl, rfl⟩
      exact ⟨fun e => huniq.forall₂.1 (e ▸ h3) hw', fun e => huniq.forall₂.2 (e ▸ h3) hw'⟩
    rw [h1, h2, D.isRigid_follow ha hr hD, hP hr D hD]

/-- Chords between opposite angles are long. -/
private theorem one_le_length (h : IsConfLoop ρ r z) (hε : 0 < ε) {K : SpaceKnot} {c : ReebChord K}
    {i j : Fin n} {θ : ℝ} (hf : c.finish.1 = point r z ε i θ)
    (hs : c.start.1 = point r z ε j (θ + Real.pi)) : 1 ≤ c.length := by
  have h1 : c.length = ‖c.start.1 - c.finish.1‖ := by
    obtain ⟨-, -, h1, -⟩ := c.start_mem
    simp [ReebChord.finish, reebFlow, norm_smul, h1, abs_of_pos c.length_pos]
  rw [h1, hf, hs, point_add_pi_sub_point]
  refine le_trans ?_ (abs_fst_le_norm_cyl _ _)
  have h2 := mul_pos hε (h.pos i θ)
  have h3 := mul_pos hε (h.pos j (θ + Real.pi))
  rw [abs_neg, abs_of_pos (by linarith)]
  linarith

/-- Half a turn in either direction ends over the opposite angle. -/
private theorem exists_point_add_pi (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (θ : ℝ) (σ : ℤˣ) :
    ∃ j, point r z ε i (θ + σ * Real.pi) = point r z ε j (θ + Real.pi) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨i, by simp⟩
  · refine ⟨(ρ ^ (-1 : ℤ)) i, ?_⟩
    rw [← point_add h]
    congr 1
    push_cast
    ring

variable (hm : 24 ≤ m) (h : IsSliced m ρ r z) (hρ : ∀ i j, ρ.SameCycle i j)
  (h' : IsSliced m ρ' r' z') (hρ' : ∀ i j, ρ'.SameCycle i j)
include hm h hρ h' hρ'

/-- **Half turns over a common half of the circle** are counted alike. -/
theorem IsSliced.eventually_wordTotal_halfTurns_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {K K' : SpaceKnot},
    IsKnot r z ε K → IsKnot r' z' ε K' → ∀ {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator},
    IsUniformCapping cap modelStructure → ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase},
    StructureTendsto 3 J modelStructure → (∀ l, IsCylindrical (J l)) → ∀ᶠ l in atTop,
    ∀ {C : ∀ c : ReebChord K, FramedCapping (J l) c}
      {C' : ∀ c : ReebChord K', FramedCapping (J l) c}, (∀ c, (C c).toEndOperator = cap K c) →
      (∀ c, (C' c).toEndOperator = cap K' c) →
    ∀ {N N' : ℝ → Space} {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
      {path : ∀ c : ReebChord K, FramedPath K N c}
      {path' : ∀ c : ReebChord K', FramedPath K' N' c}
      {c : ReebChord K} {c' : ReebChord K'} {σ δ : ℤˣ} {i : Fin n} {i' : Fin n'} {θ : ℝ},
      (∀ a ∈ Ioo (-(7 * (Real.pi / (2 * m)))) (Real.pi + 7 * (Real.pi / (2 * m))),
        point r z ε i (θ + σ * a) = point r' z' ε i' (θ + σ * a)) →
      c.finish.1 = point r z ε i θ → c.start.1 = point r z ε i (θ + σ * Real.pi) →
      c'.finish.1 = c.finish.1 → c'.start.1 = c.start.1 →
    ∀ {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')},
      IsSumOverClasses (fun D : ConeDisc K (J l) => (D.positive = c ∧ D.IsRigid) ∧
        D.IsHalfTurn σ δ) ConeDisc.IsSame
        (fun D s m => D.HasFramedSign C s ∧ D.HasFramedWeight hN path m) lineWord x →
      IsSumOverClasses (fun D : ConeDisc K' (J l) => (D.positive = c' ∧ D.IsRigid) ∧
        D.IsHalfTurn σ δ) ConeDisc.IsSame
        (fun D s m => D.HasFramedSign C' s ∧ D.HasFramedWeight hN' path' m) lineWord x' →
      wordTotal [] x = wordTotal [] x' := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_isOver_image hm hρ,
    h'.eventually_isOver_image hm hρ'] with ε (hε : 0 < ε) h1 h2 K K' hK hK' cap hcap J hJ hJl
  filter_upwards [h1 K hK J hJ hJl, h2 K' hK' J hJ hJl] with l h3 h4 C C' hC hC' N N' hN hN' path
    path' c c' σ δ i i' θ hi hf hs hf' hs' x x' hx hx'
  have hpi := Real.pi_pos
  have hw : 0 < Real.pi / (2 * m) := by positivity
  set w := Real.pi / (2 * m)
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have hI {a : ℝ} (ha : a ∈ Icc (-(6 * w)) (Real.pi + 6 * w)) :
      a ∈ Ioo (-(7 * w)) (Real.pi + 7 * w) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine wordTotal_eq_of_isOver h.toIsConfLoop hρ h'.toIsConfLoop hρ' hε hK hK' hcap hC hC'
    (U := (fun a : ℝ => point r z ε i (θ + σ * a)) '' Icc (-(6 * w)) (Real.pi + 6 * w)) ?_ hs' hf'
    .nil (fun _ _ _ => Iff.rfl) (fun D hD hP hn => ?_) (fun D hD hP hn => ?_) hx hx'
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨i, i', _, rfl, ?_⟩
    have h5 : Tendsto (fun b : ℝ => σ * (b - θ)) (𝓝 (θ + σ * a)) (𝓝 a) :=
      Continuous.tendsto' (by fun_prop) _ _ (by linear_combination a * hσ)
    filter_upwards [h5.eventually (Ioo_mem_nhds (hI ha).1 (hI ha).2)] with b hb
    have h6 := hi _ hb
    rwa [← mul_assoc, hσ, one_mul, add_sub_cancel] at h6
  · obtain ⟨j, hj⟩ := exists_point_add_pi h.toIsConfLoop ε i θ σ
    exact (h3 D i j θ (hD ▸ hf) (hD ▸ hs.trans hj)).1 (List.ofFn_eq_nil_iff.1 hn) σ hP.1
  · obtain ⟨j, hj⟩ := exists_point_add_pi h'.toIsConfLoop ε i' θ σ
    have h5 := hi 0 ⟨by linarith, by linarith⟩
    have h6 := hi Real.pi ⟨by linarith, by linarith⟩
    rw [mul_zero, add_zero] at h5
    rw [image_congr fun a ha => hi a (hI ha)]
    exact (h4 D i' j θ (hD ▸ hf'.trans (hf.trans h5)) (hD ▸ hs'.trans (hs.trans (h6.trans hj)))).1
      (List.ofFn_eq_nil_iff.1 hn) σ hP.1

/-- **Strips between long chords over common strands** are counted alike. -/
theorem IsSliced.eventually_wordTotal_strips_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {K K' : SpaceKnot},
    IsKnot r z ε K → IsKnot r' z' ε K' → ∀ {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator},
    IsUniformCapping cap modelStructure → ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase},
    StructureTendsto 3 J modelStructure → (∀ l, IsCylindrical (J l)) → ∀ᶠ l in atTop,
    ∀ {C : ∀ c : ReebChord K, FramedCapping (J l) c}
      {C' : ∀ c : ReebChord K', FramedCapping (J l) c}, (∀ c, (C c).toEndOperator = cap K c) →
      (∀ c, (C' c).toEndOperator = cap K' c) →
    ∀ {N N' : ℝ → Space} {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
      {path : ∀ c : ReebChord K, FramedPath K N c}
      {path' : ∀ c : ReebChord K', FramedPath K' N' c}
      {c b : ReebChord K} {c' b' : ReebChord K'} {i j : Fin n} {i' j' : Fin n'} {θ t : ℝ},
      (∀ a ∈ Ioo (-(4 * (Real.pi / (2 * m)))) (4 * (Real.pi / (2 * m))),
        point r z ε i (θ + a) = point r' z' ε i' (θ + a) ∧
        point r z ε j (θ + Real.pi + a) = point r' z' ε j' (θ + Real.pi + a)) →
      c.finish.1 = point r z ε i θ → c.start.1 = point r z ε j (θ + Real.pi) →
      c'.finish.1 = c.finish.1 → c'.start.1 = c.start.1 → |t| ≤ 3 * (Real.pi / (2 * m)) →
      b.finish.1 = point r z ε i (θ + t) → b.start.1 = point r z ε j (θ + Real.pi + t) →
      b'.finish.1 = b.finish.1 → b'.start.1 = b.start.1 →
    ∀ {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')},
      IsSumOverClasses (fun D : ConeDisc K (J l) => D.positive = c ∧ D.IsRigid)
        ConeDisc.IsSame (fun D s m => D.HasFramedSign C s ∧ D.HasFramedWeight hN path m)
        lineWord x →
      IsSumOverClasses (fun D : ConeDisc K' (J l) => D.positive = c' ∧ D.IsRigid)
        ConeDisc.IsSame (fun D s m => D.HasFramedSign C' s ∧ D.HasFramedWeight hN' path' m)
        lineWord x' →
      wordTotal [b] x = wordTotal [b'] x' := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_isOver_image hm hρ,
    h'.eventually_isOver_image hm hρ'] with ε (hε : 0 < ε) h1 h2 K K' hK hK' cap hcap J hJ hJl
  filter_upwards [h1 K hK J hJ hJl, h2 K' hK' J hJ hJl] with l h3 h4 C C' hC hC' N N' hN hN' path
    path' c b c' b' i j i' j' θ t hij hf hs hf' hs' ht hbf hbs hbf' hbs' x x' hx hx'
  have hpi := Real.pi_pos
  have hw : 0 < Real.pi / (2 * m) := by positivity
  set w := Real.pi / (2 * m)
  have hI {a : ℝ} (ha : a ∈ Icc (-(3 * w)) (3 * w)) : a ∈ Ioo (-(4 * w)) (4 * w) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [abs_le] at ht
  have hb : 1 ≤ b.length := one_le_length h.toIsConfLoop hε hbf (by rw [hbs]; congr 1; ring)
  have hb' : 1 ≤ b'.length := one_le_length h.toIsConfLoop hε (hbf'.trans hbf)
    (by rw [hbs', hbs]; congr 1; ring)
  -- the strands at the two angles
  have hi {a : ℝ} (θ : ℝ) {i : Fin n} {i' : Fin n'} (h : ∀ a ∈ Ioo (-(4 * w)) (4 * w),
      point r z ε i (θ + a) = point r' z' ε i' (θ + a)) (ha : a ∈ Icc (-(3 * w)) (3 * w)) :
      ∀ᶠ b in 𝓝 (θ + a), point r z ε i b = point r' z' ε i' b := by
    have h5 : Tendsto (fun b : ℝ => b - θ) (𝓝 (θ + a)) (𝓝 a) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    filter_upwards [h5.eventually (Ioo_mem_nhds (hI ha).1 (hI ha).2)] with b hb
    simpa using h _ hb
  refine wordTotal_eq_of_isOver h.toIsConfLoop hρ h'.toIsConfLoop hρ' hε hK hK' hcap hC hC'
    (U := (fun a => point r z ε i (θ + a)) '' Icc (-(3 * w)) (3 * w) ∪
      (fun a => point r z ε j (θ + Real.pi + a)) '' Icc (-(3 * w)) (3 * w)) ?_ hs' hf'
    (.cons ⟨⟨.inr ⟨t, ht, hbs.symm⟩, .inl ⟨t, ht, hbf.symm⟩⟩, hbs', hbf'⟩ .nil)
    (P := fun _ => True) (P' := fun _ => True) (fun _ _ _ => Iff.rfl) (fun D hD _ hn => ?_)
    (fun D hD _ hn => ?_) (by simpa only [and_true] using hx) (by simpa only [and_true] using hx')
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨i, i', _, rfl, hi θ (fun a ha => (hij a ha).1) ha⟩
    · exact ⟨j, j', _, rfl, hi _ (fun a ha => (hij a ha).2) ha⟩
  · refine (h3 D i j θ (hD ▸ hf) (hD ▸ hs)).2 (by simpa using congrArg List.length hn) fun l => ?_
    have h6 : D.negative l ∈ List.ofFn D.negative := List.mem_ofFn.2 ⟨l, rfl⟩
    rw [hn, List.mem_singleton] at h6
    rwa [h6]
  · have h5 := hij 0 ⟨by linarith, by linarith⟩
    rw [add_zero, add_zero] at h5
    rw [image_congr fun a ha => (hij a (hI ha)).1, image_congr fun a ha => (hij a (hI ha)).2]
    refine (h4 D i' j' θ (hD ▸ hf'.trans (hf.trans h5.1)) (hD ▸ hs'.trans (hs.trans h5.2))).2
      (by simpa using congrArg List.length hn) fun l => ?_
    have h6 : D.negative l ∈ List.ofFn D.negative := List.mem_ofFn.2 ⟨l, rfl⟩
    rw [hn, List.mem_singleton] at h6
    rwa [h6]

end

end KnotContact.Thin

end
