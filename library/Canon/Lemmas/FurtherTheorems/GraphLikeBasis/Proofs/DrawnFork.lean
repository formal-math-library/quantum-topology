/-
A fork drawn in the collar of a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkPlaces
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnDiagram
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkOutside
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.TanglePairs

/-!
# Vertices drawn in the collar

The curves of a state off a fork disc follow the collar of the handlebody near the rim.  If a planar
matching without turnbacks is drawn at their ends on the rim of the disc, the new curves are a state
off the fork disc whose strands end at both points of the fork.

## Main results

* `FurtherTheorems.GraphLikeBasis.joinsApart_image_of_isPlanarTangle`: the drawing joins its three
  bundles of strands apart.
* `FurtherTheorems.GraphLikeBasis.IsDrawnOver.inter_eq`: in a part of the surface the new curves are
  the drawing and the old curves below it.
* `FurtherTheorems.GraphLikeBasis.IsForkState.isForkState_of_isDrawnOver`: the new state.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter TemperleyLiebB Skein Skein.StripGraph
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A planar tangle lies in its strip and meets the sides in its ends. -/
theorem mem_of_isPlanarTangle {m n k : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} (hab : a < b)
    {Y : Set (ℝ × ℝ)} {M : PlanarMatching m n} (hY : IsPlanarTangle x y a b Y M k) :
    (∀ z ∈ Y, z.2 ∈ Icc a b) ∧ ∀ s, ((s, a) ∈ Y ↔ s ∈ range x) ∧ ((s, b) ∈ Y ↔ s ∈ range y) := by
  obtain ⟨K, O, rfl, hK, hO, -⟩ := hY.exists_pieces
  have key : ∀ s r, (s, r) ∈ (⋃ z, K z) ∪ ⋃ i, O i → r = a ∨ r = b →
      ∃ z, (s, r) = Canon.Skein.stripEnd x y a b z := by
    rintro s r (h | h) hr
    · obtain ⟨z, hz⟩ := mem_iUnion.1 h
      exact ((hK z).2.2.2.2 _ hz).2 hr |>.elim (⟨z, ·⟩) (⟨_, ·⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h1 := (hO i).2.2 _ hi
      rcases hr with rfl | rfl
      exacts [(lt_irrefl _ h1.1).elim, (lt_irrefl _ h1.2).elim]
  have hend : ∀ z, Canon.Skein.stripEnd x y a b z ∈ (⋃ z, K z) ∪ ⋃ i, O i := fun z =>
    Or.inl (mem_iUnion.2 ⟨z, (hK z).2.2.1⟩)
  refine ⟨?_, fun s => ⟨⟨fun h => ?_, ?_⟩, fun h => ?_, ?_⟩⟩
  · rintro z (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [((hK i).2.2.2.2 z hi).1, Ioo_subset_Icc_self ((hO i).2.2 z hi)]
  · obtain ⟨i | i, h1⟩ := key s a h (Or.inl rfl)
    exacts [⟨i, (congrArg Prod.fst h1).symm⟩, (hab.ne (congrArg Prod.snd h1)).elim]
  · rintro ⟨i, rfl⟩
    exact hend (.inl i)
  · obtain ⟨i | i, h1⟩ := key s b h (Or.inr rfl)
    exacts [(hab.ne' (congrArg Prod.snd h1)).elim, ⟨i, (congrArg Prod.fst h1).symm⟩]
  · rintro ⟨i, rfl⟩
    exact hend (.inr i)

/-- If a matching has no turnbacks at the bottom, and those at the top join the first `a` points to
the others, it pairs points of different bundles. -/
theorem exists_label {a b m : ℕ} {V : PlanarMatching m (a + b)}
    (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)) :
    ∃ label : Fin (a + b) ⊕ Fin m → Fin 3, (∀ z, label (V.reflect.partner z) ≠ label z) ∧
      (∀ k, label (.inr k) = 0) ∧ (∀ k : Fin a, label (.inl (k.castAdd b)) = 1) ∧
        ∀ k : Fin b, label (.inl (k.natAdd a)) = 2 := by
  let l : Fin (a + b) → Fin 3 := fun k => if (k : ℕ) < a then 1 else 2
  have hl : ∀ k, l k ≠ 0 := fun k => by
    simp only [l]
    split_ifs <;> decide
  refine ⟨Sum.elim l fun _ => 0, ?_, fun _ => rfl, fun k => if_pos k.2, fun k => if_neg (by simp)⟩
  rintro (k | k)
  · show Sum.elim l (fun _ => 0) (V.partner (.inr k)).swap ≠ l k
    rcases h : V.partner (.inr k) with i | k'
    · exact (hl k).symm
    · show l k' ≠ l k
      have h1 := hV' k k' h
      by_cases h2 : (k : ℕ) < a <;> by_cases h3 : (k' : ℕ) < a <;> simp [l, h2, h3] at h1 ⊢
  · show Sum.elim l (fun _ => 0) (V.partner (.inl k)).swap ≠ 0
    rcases h : V.partner (.inl k) with i | k'
    exacts [(hV k i h).elim, hl k']

/-- **The drawing of a vertex joins its three bundles apart**: the strands at the bottom, and the
two bundles of `a` and `b` strands at the top. -/
theorem joinsApart_image_of_isPlanarTangle {X : Type*} [TopologicalSpace X] [T2Space X] {a b m : ℕ}
    {V : PlanarMatching m (a + b)} (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a))
    {x : Fin (a + b) → ℝ} {y : Fin m → ℝ} {d d' : ℝ} {Y R : Set (ℝ × ℝ)}
    (hY : IsPlanarTangle x y d d' Y V.reflect 0) (hR : IsCompact R) (hYR : Y ⊆ R) {g : ℝ × ℝ → X}
    (hg : ContinuousOn g R) (hi : InjOn g R) :
    JoinsApart (g '' Y) ![range fun k => g (y k, d'), range fun k : Fin a => g (x (k.castAdd b), d),
      range fun k : Fin b => g (x (k.natAdd a), d)] := by
  obtain ⟨label, hlab, hl0, hl1, hl2⟩ := exists_label hV hV'
  have hend : ∀ z, Canon.Skein.stripEnd x y d d' z ∈ Y := fun z => by
    obtain ⟨K, O, rfl, hK, -⟩ := hY.exists_pieces
    exact Or.inl (mem_iUnion.2 ⟨z, (hK z).2.2.1⟩)
  have h1 := (joinsApart_of_isPlanarTangle hY hlab).image hR hg hi hYR fun i => by
    rintro _ ⟨z, -, rfl⟩
    exact hYR (hend z)
  refine (congrArg (JoinsApart _) (funext fun i => ?_)).mp h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k | k, rfl, rfl⟩, rfl⟩
    · refine k.addCases (fun j => ?_) (fun j => ?_)
      · rw [hl1]
        exact ⟨j, rfl⟩
      · rw [hl2]
        exact ⟨j, rfl⟩
    · rw [hl0]
      exact ⟨k, rfl⟩
  · fin_cases i
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨.inr k, hl0 k, rfl⟩, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨.inl (k.castAdd b), hl1 k, rfl⟩, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨.inl (k.natAdd a), hl2 k, rfl⟩, rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]
  {nV nE : ℕ} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {ρ : F → ℝ} {c : ℝ → F} {B : Set F}
  {σ σ' : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} {D' : ∀ e, Diagram (σ' e) (σ' e)}
  {C C' : Set F} {i₁ i₂ : Fin P.count}

omit [T2Space F] in
/-- The ends of the strands of an edge at a banded point, seen from the point. -/
theorem IsFlatPresentation.range_endPoint (hκ : IsFlatPresentation G o point P H κ)
    {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) {i : Fin P.count}
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)) (σ : Fin nE → ℕ) :
    range (G.endPoint σ h.1 h.2) =
      range fun k => shadow H κ 0 (P.interval i (cableCentre (σ h.1) k)) := by
  obtain ⟨ε, hε, h1⟩ := hκ.exists_sign hh hi
  have h2 : ∀ k, shadow H κ 0 (P.interval i (cableCentre (σ h.1) k)) =
      G.strip h.1 (if h.2 then 1 else 0, ε * cableCentre (σ h.1) k) := fun k =>
    congrArg Prod.fst (h1 _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)))
  simp only [h2]
  rcases hε with rfl | rfl
  · simp only [one_mul]
    rfl
  · simp only [neg_one_mul, ← cableCentre_rev]
    exact (Fin.rev_surjective.range_comp (G.endPoint σ h.1 h.2)).symm

omit [T2Space F] in
/-- Next to the rim a fork disc contains the lines of the collar over the inner part of its arc. -/
theorem IsForkDisc.exists_shadow_mem (hB : IsForkDisc G h₁ h₂ h₃ ρ c B)
    (hκ : IsFlatPresentation G o point P H κ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    {γ : ℝ → S.surface.carrier} (hγ : Continuous γ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ₁ : φ (-(3 / 4)) = -1) (hφ₂ : φ (3 / 4) = 1)
    (hγc : ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0)) {η : ℝ}
    (hη : η < 3 / 4) :
    ∃ ε > 0, ∀ s, |s| ≤ η → ∀ r ∈ Ico 0 ε, shadow H κ r (γ s) ∈ B := by
  have hc : Continuous fun q : ℝ × ℝ => shadow H κ q.1 (γ q.2) :=
    continuous_fst.comp (hκ.contMDiff.continuous.comp ((continuous_outCollar_mk H).comp
      (continuous_fst.prodMk (hγ.comp continuous_snd))))
  have hρ : ∀ r y, 0 ≤ ρ (shadow H κ r y) := fun r y =>
    (sq_nonneg _).trans (hr.subset (mem_range_self (f := κ) _))
  have key := (isCompact_Icc (a := -η) (b := η)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r s => shadow H κ r (γ s) ∈ B) fun s hs => by
      have h1 : shadow H κ 0 (γ s) = c (φ s) := congrArg Prod.fst (hγc s)
      have h2 : Tendsto (fun q : ℝ × ℝ => shadow H κ q.1 (γ q.2)) (𝓝 (0, s))
          (𝓝[{x | 0 ≤ ρ x}] c (φ s)) := tendsto_nhdsWithin_iff.2
        ⟨h1 ▸ hc.continuousAt, .of_forall fun q => hρ _ _⟩
      exact h2 (hB.mem_nhdsWithin _ ⟨hφ₁ ▸ hφ (by linarith [hs.1]), hφ₂ ▸ hφ (by linarith [hs.2])⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε, hε, fun s hs r hr => hball ?_ s (abs_le.1 hs)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
  exact hr.2

section Push

variable {ε d t : ℝ} {γ : ℝ → S.surface.carrier} {Y : Set (ℝ × ℝ)} {β : ℝ → ℝ} {f : F → F}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Below the depth of a drawing nothing changes. -/
theorem IsDrawnOver.inter_image_eq (hdraw : IsDrawnOver H κ γ d Y C C')
    (hp : IsRimPush H κ ρ ε d β f) (hB : ∀ x ∈ B, 0 ≤ ρ x) : C' ∩ f '' B = C ∩ f '' B := by
  ext x
  refine and_congr_left ?_
  rintro ⟨x, hx, rfl⟩
  exact hdraw.off _ fun y hy r hr he => (hp.le_depth x (hB x hx) y hy r hr.1 he).not_gt hr.2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- If the curves leave a part of the surface over an arc only, then after a change of the collar
over the arc they consist of the drawing and of the curves below it. -/
theorem IsDrawnOver.inter_eq (hdraw : IsDrawnOver H κ γ d Y C C') (hp : IsRimPush H κ ρ ε d β f)
    (hB : ∀ x ∈ B, 0 ≤ ρ x) (hv : IsVertical H κ ε C)
    (hinj : ∀ {y y'}, y ∈ levelZero H κ → y' ∈ levelZero H κ → ∀ {r r'}, r ∈ Ico 0 ε →
      r' ∈ Ico 0 ε → shadow H κ r y = shadow H κ r' y' → r = r' ∧ y = y')
    (ht : t ≤ 1) (hY : ∀ z ∈ Y, |z.1| ≤ t)
    (hmem : ∀ s, |s| ≤ t → ∀ r ∈ Ico 0 ε, shadow H κ r (γ s) ∈ B)
    (hline : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ∈ B → shadow H κ 0 y ∈ C →
      ∃ s, |s| ≤ t ∧ γ s = y) :
    C' ∩ B =
      C' ∩ ((fun w : ℝ × ℝ => shadow H κ w.2 (γ w.1)) '' (Icc (-t) t ×ˢ Icc 0 d) ∪ f '' B) := by
  have hdε := hp.depth_lt
  refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩) (fun x hx => ⟨hx.1, ?_⟩)
  · by_cases h : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x
    · exact Or.inr ⟨x, hx.2, hp.apply_eq_self x (hB x hx.2) h⟩
    push Not at h
    obtain ⟨y, hy, r, hr, rfl⟩ := h
    rcases le_or_gt r d with hrd | hrd
    · rcases (hdraw.mem_iff y hy r ⟨hr.1, hrd⟩).1 hx.1 with ⟨z, hz, rfl, rfl⟩ | h1
      · exact Or.inl ⟨z, ⟨abs_le.1 (hY z hz), hr.1, hrd⟩, rfl⟩
      · obtain ⟨s, hs, hsy⟩ := hline y hy r hr hx.2 h1.1
        exact (h1.2 ⟨s, abs_le.1 (hs.trans ht), hsy⟩).elim
    · have h1 : shadow H κ r y ∈ C := (hdraw.off _ fun y' hy' r' hr' he =>
        (hr'.2.trans hrd).ne (hinj hy' hy ⟨hr'.1, hr'.2.trans hdε⟩ hr he).1).1 hx.1
      obtain ⟨s, hs, rfl⟩ := hline y hy r hr hx.2 ((hv y hy r hr).1 h1)
      obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc (hp.pos.trans hdε).le
        hp.continuous.continuousOn
        ⟨hp.zero.trans_le hrd.le, hr.2.le.trans_eq (hp.eq_self ε le_rfl).symm⟩
      have h2 : r' ∈ Ico 0 ε := ⟨hr'.1, lt_of_le_of_ne hr'.2 fun h2 => hr.2.ne (by
        rw [h2, hp.eq_self ε le_rfl])⟩
      exact Or.inr ⟨_, hmem s hs r' h2, hp.apply_shadow _ hy r' h2⟩
  · rcases hx.2 with ⟨w, hw, rfl⟩ | h
    · exact hmem _ (abs_le.2 hw.1) _ ⟨hw.2.1, hw.2.2.trans_lt hdε⟩
    obtain ⟨x, ⟨hxC, hxB⟩, rfl⟩ := (hp.image_inter_of_isVertical hv hB).superset
      ((hdraw.inter_image_eq hp hB).subset ⟨hx.1, h⟩)
    by_cases h : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x
    · rwa [hp.apply_eq_self x (hB x hxB) h]
    push Not at h
    obtain ⟨y, hy, r, hr, rfl⟩ := h
    obtain ⟨s, hs, rfl⟩ := hline y hy r hr hxB ((hv y hy r hr).1 hxC)
    rw [hp.apply_shadow _ hy r hr]
    exact hmem _ hs _ ⟨hp.pos.le.trans (hp.depth_mem hr).1, (hp.depth_mem hr).2⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- If nothing runs on the second edge of a fork, the curves in its pushed disc join the end of the
third strip to the rim. -/
theorem IsForkState.exists_connectedComponentIn_image (hC : IsForkState G h₁ h₂ h₃ B σ D C)
    (hσ : σ h₂.1 = 0) (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hp : IsRimPush H κ ρ ε d β f) (hv : IsVertical H κ ε C)
    (hnot : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, ∀ r' ∈ Ico 0 ε, shadow H κ r y ∈ B →
      shadow H κ r' y ∉ offFork G h₁ h₂ h₃) {x : F} (hx : x ∈ C ∩ f '' B) :
    ∃ p ∈ f '' range (G.endPoint σ h₁.1 !h₁.2), ∃ q ∈ range (G.endPoint σ h₃.1 h₃.2),
      connectedComponentIn (C ∩ f '' B) x ∩
        (f '' range (G.endPoint σ h₁.1 !h₁.2) ∪ range (G.endPoint σ h₃.1 h₃.2)) = {p, q} := by
  have h₃C := hC.gate h₃ hf.ne.2.1.symm hf.ne.2.2.symm
  have : IsEmpty (Fin (σ h₂.1)) := by
    rw [hσ]
    infer_instance
  have hS : ∀ i : Fin 3, ![range (G.endPoint σ h₃.1 h₃.2), range (G.endPoint σ h₁.1 !h₁.2),
      range (G.endPoint σ h₂.1 !h₂.2)] i ⊆ B := fun i => by
    fin_cases i
    · exact (h₃C.symm.subset.trans inter_subset_right).trans
        ((stripEnd_subset_disc G h₃).trans hB.vertex)
    · exact (range_subset_iff.2 fun k => G.endPoint_mem_strip _ _ _ _).trans hB.left
    · exact (range_subset_iff.2 fun k => G.endPoint_mem_strip _ _ _ _).trans hB.right
  have hJ := hC.join.image hB.isCompact (hp.continuousOn.mono hB.nonneg)
    (hp.injOn.mono hB.nonneg) inter_subset_right hS
  rw [hp.image_inter_of_isVertical hv hB.nonneg] at hJ
  -- the push does not move the end of the third strip
  have h₃f : f '' range (G.endPoint σ h₃.1 h₃.2) = range (G.endPoint σ h₃.1 h₃.2) := by
    refine (image_congr (g := fun x => x) fun x hx => ?_).trans (image_id' _)
    have h2 := (hB.inter_offFork hf).superset (h₃C.superset hx).2
    refine hp.apply_eq_self x (hB.nonneg x h2.1) fun y hy r hr he => ?_
    subst he
    exact hnot y hy r hr r hr h2.1 h2.2
  obtain ⟨i, j, hij, p, hp', q, hq', h⟩ := hJ x hx
  have hun : ⋃ l, f '' (![range (G.endPoint σ h₃.1 h₃.2), range (G.endPoint σ h₁.1 !h₁.2),
      range (G.endPoint σ h₂.1 !h₂.2)] : Fin 3 → Set F) l =
      f '' range (G.endPoint σ h₁.1 !h₁.2) ∪ f '' range (G.endPoint σ h₃.1 h₃.2) := by
    refine Subset.antisymm (iUnion_subset fun l => ?_)
      (union_subset (subset_iUnion_of_subset 1 subset_rfl) (subset_iUnion_of_subset 0 subset_rfl))
    fin_cases l
    · exact subset_union_right
    · exact subset_union_left
    · show f '' range (G.endPoint σ h₂.1 !h₂.2) ⊆ _
      rw [range_eq_empty, image_empty]
      exact empty_subset _
  rw [hun, h₃f] at h
  have he : ∀ p, p ∉ f '' range (G.endPoint σ h₂.1 !h₂.2) := by
    rw [range_eq_empty, image_empty]
    exact fun p => notMem_empty p
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨q, hq', p, h₃f.subset hp', h.trans (pair_comm _ _)⟩
  · exact (he _ hq').elim
  · exact ⟨p, hp', q, h₃f.subset hq', h⟩
  · exact (hij rfl).elim
  · exact (he _ hq').elim
  · exact (he _ hp').elim
  · exact (he _ hp').elim
  · exact (he _ hp').elim

end Push

/-- **A vertex drawn in the collar.**  The curves `C` are a state off the fork disc, with all
strands on the first edge of the fork.  If the matching `V`, which has no turnbacks at any of its
three bundles, is drawn at their ends on the rim, in the collar over the wide interval of the two
points of the fork, the new curves are a state off the fork disc whose strands end at both
points. -/
theorem IsForkState.isForkState_of_isDrawnOver (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃) {a b m : ℕ}
    {γ : ℝ → S.surface.carrier} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    (hφ₁ : φ (-(3 / 4)) = -1) (hφ₂ : φ (3 / 4) = 1) (hγ : IsWideInterval P i₁ i₂ γ)
    (hγc : ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0))
    {V : PlanarMatching m (a + b)} (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a))
    (hσ : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → σ' e = σ e ∧ HEq (D' e) (D e))
    (hσ₁ : σ' h₁.1 = m) (hσ₂ : σ' h₂.1 = 0) (ha : σ h₁.1 = a) (hb : σ h₂.1 = b)
    (hC : IsForkState G h₁ h₂ h₃ B σ' D' C) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hv : IsVertical H κ ε₁ C)
    {η : ℝ} (hη : η < 3 / 4) :
    ∃ ε₀ > 0, ∀ (d : ℝ) (Y : Set (ℝ × ℝ)) (C' : Set F), 0 < d → d < ε₀ →
      (∀ z ∈ Y, |z.1| ≤ η) →
      IsPlanarTangle (forkPlaces a b) (fun k => (cableCentre m k - 2) / 4) 0 d Y V.reflect 0 →
      IsDrawnOver H κ γ d Y C C' → IsForkState G h₁ h₂ h₃ B σ D C' := by
  subst hσ₁ ha hb
  set pl : Fin (σ' h₁.1) → ℝ := fun k => (cableCentre (σ' h₁.1) k - 2) / 4 with hpl
  obtain ⟨t, ht, hηt, hplt⟩ : ∃ t < (3 / 4 : ℝ), η ≤ t ∧ ∀ k, |pl k| ≤ t := by
    obtain ⟨u, hu, -, h1⟩ := exists_lt_one_abs_cableCentre_le σ' zero_lt_one
    refine ⟨max η ((2 + u) / 4), max_lt hη (by linarith), le_max_left _ _, fun k =>
      le_max_of_le_right ?_⟩
    have h2 := abs_le.1 (h1 _ k)
    have h3 := cableCentre_mem_Ioo k
    rw [abs_le]
    constructor <;> simp only [pl] <;> linarith [h2.1, h3.1, h3.2]
  obtain ⟨ε₂, hε₂, hmemB⟩ := hB.exists_shadow_mem hκ hr hγ.contMDiff.continuous
    (strictMono_of_deriv_pos hφ') hφ₁ hφ₂ hγc ht
  obtain ⟨ε₃, hε₃, hnot⟩ := hB.exists_shadow_notMem hf hκ hρ hr h0
  obtain ⟨ε₄, hε₄, hoff⟩ := hκ.exists_inter_offFork_eq hi₁ hi₂ hf hγ hε₁ hv
  refine ⟨min (min d₀ ε₁) (min ε₂ (min ε₃ ε₄)),
    lt_min (lt_min hd₀ hε₁) (lt_min hε₂ (lt_min hε₃ hε₄)), fun d Y C' hd hdε hYη hYV hdraw => ?_⟩
  obtain ⟨ε, hdε', hε⟩ := exists_between hdε
  obtain ⟨⟨hεd₀, hεε₁⟩, hεε₂, hεε₃, hεε₄⟩ :
      (ε < d₀ ∧ ε < ε₁) ∧ ε < ε₂ ∧ ε < ε₃ ∧ ε < ε₄ := by
    simpa only [lt_min_iff] using hε
  have hγl : ∀ s, γ s ∈ levelZero H κ := fun s => congrArg Prod.snd (hγc s)
  have hγ0 : ∀ s, shadow H κ 0 (γ s) = c (φ s) := fun s => congrArg Prod.fst (hγc s)
  have hinj : ∀ {y y'}, y ∈ levelZero H κ → y' ∈ levelZero H κ → ∀ {r r'}, r ∈ Ico 0 ε →
      r' ∈ Ico 0 ε → shadow H κ r y = shadow H κ r' y' → r = r' ∧ y = y' :=
    fun hy hy' r r' hr hr' => hκ.shadow_injective hlev hy hy' ⟨hr.1, hr.2.trans hεd₀⟩
      ⟨hr'.1, hr'.2.trans hεd₀⟩
  have hεpos := hd.trans hdε'
  have hdI : d ∈ Ico 0 ε := ⟨hd.le, hdε'⟩
  have h0I : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, hεpos⟩
  have hY1 : ∀ z ∈ Y, |z.1| ≤ 1 := fun z hz => (hYη z hz).trans (by linarith)
  obtain ⟨hgate, hstrip, hdisc⟩ := hC.of_inter_offFork_eq hf hσ
    (hoff d Y C' (hdε'.trans hεε₄) hY1 hdraw)
  obtain ⟨hYd, hYe⟩ := mem_of_isPlanarTangle hd hYV
  -- the curves in the collar over the arc
  have hdr : ∀ s, |s| ≤ 1 → ∀ r ∈ Icc 0 d, (shadow H κ r (γ s) ∈ C' ↔ (s, r) ∈ Y) := by
    intro s hs r hr'
    rw [hdraw.mem_iff _ (hγl s) r hr']
    constructor
    · rintro (⟨z, hz, rfl, hzs⟩ | ⟨-, h⟩)
      · rwa [← hγ.injOn (abs_le.1 (hY1 z hz)) (abs_le.1 hs) hzs]
      · exact (h ⟨s, abs_le.1 hs, rfl⟩).elim
    · exact fun h => Or.inl ⟨_, h, rfl, rfl⟩
  have hplace : ∀ s, |s| ≤ 1 → (shadow H κ 0 (γ s) ∈ C ↔ s ∈ range pl) := fun s hs => by
    rw [← (hYe s).2, ← hdr s hs d ⟨hd.le, le_rfl⟩, hdraw.off,
      hv _ (hγl s) d ⟨hd.le, hdε'.trans hεε₁⟩]
    exact fun y hy r hr' he => hr'.2.ne (hinj hy (hγl s) ⟨hr'.1, hr'.2.trans hdε'⟩ hdI he).1
  have hplI : ∀ k, |pl k| ≤ 1 := fun k => (hplt k).trans (by linarith)
  -- the rim of the disc, and the curves which leave the disc through it
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  have hrim : ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ B → ∃ s, |s| ≤ 1 ∧ γ s = y := fun y hy h => by
    have h1 : ρ (shadow H κ 0 y) = 0 := eq_zero_of_mem_boundary hr hint
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)) hy
    obtain ⟨u, hu, hcu⟩ := hB.rim.subset ⟨h, h1⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num : -(3 / 4 : ℝ) ≤ 3 / 4)
      hφ.continuous.continuousOn (show u ∈ Icc (φ (-(3 / 4))) (φ (3 / 4)) by rwa [hφ₁, hφ₂])
    exact ⟨s, (abs_le.2 hs).trans (by norm_num), (hinj (hγl s) hy h0I h0I ((hγ0 s).trans hcu)).2⟩
  have hfork : G.disc (G.ends h₃.1 h₃.2) ∪ edgeStrip G h₁.1 ∪ edgeStrip G h₂.1 ⊆ B :=
    union_subset (union_subset hB.vertex hB.left) hB.right
  have hline : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ∈ B → shadow H κ 0 y ∈ C →
      ∃ k, γ (pl k) = y := fun y hy r hr' h h' => by
    have h1 := hnot y hy r ⟨hr'.1, hr'.2.trans hεε₃⟩ 0 ⟨le_rfl, hε₃⟩ h
    obtain ⟨s, hs, rfl⟩ := hrim y hy ((hC.subset h').elim (fun h =>
      hfork ((pointSurface_subset_offFork G h₁ h₂ h₃ h).resolve_right h1)) id)
    exact ((hplace s hs).1 h').imp fun k hk => by rw [hk]
  have hmem : ∀ s, |s| ≤ t → ∀ r ∈ Ico 0 ε, shadow H κ r (γ s) ∈ B := fun s hs r hr' =>
    hmemB s hs r ⟨hr'.1, hr'.2.trans hεε₂⟩
  -- the ends of the strands at the two points
  have hend₁ : ∀ τ : Fin nE → ℕ, range (G.endPoint τ h₁.1 !h₁.2) =
      range fun k => shadow H κ 0 (γ ((cableCentre (τ h₁.1) k - 2) / 4)) := fun τ => by
    rw [hκ.range_endPoint (h := (h₁.1, !h₁.2)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.left⟩)
      hi₁]
    simp only [hγ.left _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo _))]
  have hend₂ : ∀ τ : Fin nE → ℕ, range (G.endPoint τ h₂.1 !h₂.2) =
      range fun k => shadow H κ 0 (γ ((cableCentre (τ h₂.1) k + 2) / 4)) := fun τ => by
    rw [hκ.range_endPoint (h := (h₂.1, !h₂.2)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.right⟩)
      hi₂]
    simp only [hγ.right _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo _))]
  have key : ∀ {h : Fin nE × Bool} {i : Fin P.count} {g : ℝ → ℝ},
      (G.halfEdges (G.ends h.1 h.2)).card = 1 →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h.1 (if h.2 then 1 else 0, 0), 0) →
      (∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t = γ (g t)) → (∀ t ∈ Icc (-1 : ℝ) 1, |g t| ≤ 1) →
      (∀ t ∈ Icc (-1 : ℝ) 1, g t ∈ range (forkPlaces (σ h₁.1) (σ h₂.1)) ↔
        t ∈ range (cableCentre (σ h.1))) →
      C' ∩ stripEnd G h = range (G.endPoint σ h.1 h.2) := by
    intro h i g hh hi hg hg1 hgf
    have hh' : h ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩
    have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, (shadow H κ 0 (P.interval i t) ∈ C' ↔
        t ∈ range (cableCentre (σ h.1))) := fun t ht => by
      rw [hg t ht, hdr _ (hg1 t ht) 0 ⟨le_rfl, hd.le⟩, (hYe _).1, hgf t ht]
    rw [hκ.range_endPoint hh' hi]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hx'⟩
      obtain ⟨t, ht, htx⟩ := (hκ.image_interval hh' hi).superset
        (show (x, (0 : ℝ)) ∈ stripEnd G h ×ˢ {0} from ⟨hx', rfl⟩)
      obtain rfl : shadow H κ 0 (P.interval i t) = x := congrArg Prod.fst htx
      obtain ⟨k, rfl⟩ := (h1 t ht).1 hx
      exact ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      have hk := Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
      exact ⟨(h1 _ hk).2 ⟨k, rfl⟩, ((hκ.image_interval hh' hi).subset ⟨_, hk, rfl⟩).1⟩
  refine ⟨fun x hx => ?_, fun h hh₁ hh₂ => ?_, hstrip, hdisc, ?_⟩
  · by_cases h : ∃ y ∈ levelZero H κ, ∃ r ∈ Ico 0 d, shadow H κ r y = x
    · obtain ⟨y, hy, r, hr', rfl⟩ := h
      rcases (hdraw.mem_iff y hy r (Ico_subset_Icc_self hr')).1 hx with ⟨z, hz, rfl, rfl⟩ | h1
      · exact Or.inr (hmem _ ((hYη z hz).trans hηt) _ ⟨hr'.1, hr'.2.trans hdε'⟩)
      · exact hC.subset ((hv y hy r ⟨hr'.1, hr'.2.trans (hdε'.trans hεε₁)⟩).2 h1.1)
    · push Not at h
      exact hC.subset ((hdraw.off x h).1 hx)
  · by_cases h1 : h.1 = h₁.1
    · obtain rfl : h = (h₁.1, !h₁.2) := Prod.ext h1 ((Bool.eq_or_eq_not h.2 h₁.2).resolve_left
        fun h2 => hh₁ (Prod.ext h1 h2))
      exact key hf.left hi₁ hγ.left
        (fun t ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht => sub_mem_range_forkPlaces ht
    by_cases h2 : h.1 = h₂.1
    · obtain rfl : h = (h₂.1, !h₂.2) := Prod.ext h2 ((Bool.eq_or_eq_not h.2 h₂.2).resolve_left
        fun h3 => hh₂ (Prod.ext h2 h3))
      exact key hf.right hi₂ hγ.right
        (fun t ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht => add_mem_range_forkPlaces ht
    exact hgate h h1 h2
  · obtain ⟨β, f, hp⟩ :=
      exists_isRimPush hκ.contMDiff.continuous hκ.injective hr hlev hd hdε' hεd₀
    have hvε : IsVertical H κ ε C := fun y hy r hr' => hv y hy r ⟨hr'.1, hr'.2.trans hεε₁⟩
    have hCL := hdraw.inter_image_eq hp hB.nonneg
    have hBU := hdraw.inter_eq hp hB.nonneg hvε hinj (by linarith)
      (fun z hz => (hYη z hz).trans hηt) hmem fun y hy r hr' h h' =>
        (hline y hy r hr' h h').imp' pl fun k hk => ⟨hplt k, hk⟩
    have hbelow : ∀ x ∈ C ∩ f '' B, _ := fun x hx => hC.exists_connectedComponentIn_image hσ₂ hB hf
      hp hvε (fun y hy r hr' r' hr'' => hnot y hy r ⟨hr'.1, hr'.2.trans hεε₃⟩ r'
        ⟨hr''.1, hr''.2.trans hεε₃⟩) hx
    let Ψ : ℝ × ℝ → F := fun w => shadow H κ w.2 (γ w.1)
    let R : Set (ℝ × ℝ) := Icc (-t) t ×ˢ Icc 0 d
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hΨ : Continuous Ψ := continuous_fst.comp (hκ.contMDiff.continuous.comp
      ((continuous_outCollar_mk H).comp
        (continuous_snd.prodMk (hγ.contMDiff.continuous.comp continuous_fst))))
    have hRt : ∀ w ∈ R, |w.1| ≤ t ∧ |w.1| ≤ 1 ∧ w.2 ∈ Ico 0 ε := fun w hw =>
      ⟨abs_le.2 hw.1, (abs_le.2 hw.1).trans (by linarith), hw.2.1, hw.2.2.trans_lt hdε'⟩
    have hΨi : InjOn Ψ R := fun w hw w' hw' h => by
      obtain ⟨h1, h2⟩ := hinj (hγl _) (hγl _) (hRt w hw).2.2 (hRt w' hw').2.2 h
      exact Prod.ext (hγ.injOn (abs_le.1 (hRt w hw).2.1) (abs_le.1 (hRt w' hw').2.1) h2) h1
    have hYR : Y ⊆ R := fun z hz => ⟨abs_le.1 ((hYη z hz).trans hηt), hYd z hz⟩
    have hCK : C' ∩ Ψ '' R = Ψ '' Y := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hx, w, hw, rfl⟩
        exact ⟨w, (hdr _ (hRt w hw).2.1 _ hw.2).1 hx, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨(hdr _ (hRt w (hYR hw)).2.1 _ (hYR hw).2).2 hw, w, hYR hw, rfl⟩
    have hA := joinsApart_image_of_isPlanarTangle hV hV' hYV hR hYR hΨ.continuousOn hΨi
    rw [← hCK] at hA
    have hYp : ∀ k, (pl k, d) ∈ Y := fun k => (hYe _).2.2 ⟨k, rfl⟩
    have hYf : ∀ k, (forkPlaces (σ h₁.1) (σ h₂.1) k, 0) ∈ Y := fun k => (hYe _).1.2 ⟨k, rfl⟩
    have hU := hA.union (i₀ := 0) (L := f '' B) (S' := range (G.endPoint σ h₃.1 h₃.2))
      (hR.image hΨ).isClosed
      (hB.isCompact.image_of_continuousOn (hp.continuousOn.mono hB.nonneg)).isClosed
      (finite_iUnion fun i => by fin_cases i <;> exact finite_range _) ?_ ?_ ?_ (finite_range _)
      ?_ ?_
    · rw [hBU]
      refine (congrArg (JoinsApart _) (funext fun i => ?_)).mp hU
      fin_cases i
      · rfl
      · refine Eq.trans ?_ (hend₁ σ).symm
        exact congrArg range (funext fun k => by simp only [Ψ, forkPlaces_castAdd])
      · refine Eq.trans ?_ (hend₂ σ).symm
        exact congrArg range (funext fun k => by simp only [Ψ, forkPlaces_natAdd])
    · intro i
      fin_cases i <;> rintro _ ⟨k, rfl⟩
      exacts [⟨_, hYR (hYp k), rfl⟩, ⟨_, hYR (hYf _), rfl⟩, ⟨_, hYR (hYf _), rfl⟩]
    · have h1 : ∀ k k', Ψ (pl k', d) ≠ Ψ (forkPlaces _ _ k, 0) := fun k k' h =>
        hd.ne' (congrArg Prod.snd (hΨi (hYR (hYp k')) (hYR (hYf k)) h))
      intro i hi
      rw [Set.disjoint_left]
      fin_cases i
      · exact (hi rfl).elim
      · rintro _ ⟨k, rfl⟩ ⟨k', h⟩
        exact h1 _ _ h
      · rintro _ ⟨k, rfl⟩ ⟨k', h⟩
        exact h1 _ _ h
    · rw [hCK]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨w, hw, rfl⟩, x, hx, hxw⟩
        have h1 : w.2 = d := le_antisymm (hYd w hw).2
          (hp.le_depth x (hB.nonneg x hx) _ (hγl w.1) _ (hYd w hw).1 hxw.symm)
        obtain ⟨k, hk⟩ := (hYe w.1).2.1 (by rwa [← h1])
        exact ⟨k, congrArg Ψ (Prod.ext hk h1.symm)⟩
      · rintro _ ⟨k, rfl⟩
        refine ⟨⟨_, hYp k, rfl⟩, _, hmem _ (hplt k) 0 h0I, ?_⟩
        rw [hp.apply_shadow _ (hγl _) 0 h0I, hp.zero]
    · rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨w, hw, he⟩
      have h1 := (hB.inter_offFork hf).superset
        ⟨_, Ioo_subset_Icc_self (cableCentre_mem_Ioo k), rfl⟩
      have h2 : w.2 ∈ Ico 0 ε₃ := ⟨hw.2.1, (hRt w hw).2.2.2.trans hεε₃⟩
      exact hnot (γ w.1) (hγl _) w.2 h2 w.2 h2 (hmem _ (hRt w hw).1 _ (hRt w hw).2.2)
        (show Ψ w ∈ _ from he ▸ h1.2)
    · have h1 : f '' range (G.endPoint σ' h₁.1 !h₁.2) = range fun k => Ψ (pl k, d) := by
        rw [hend₁, ← range_comp]
        refine congrArg range (funext fun k => ?_)
        rw [comp_apply, hp.apply_shadow _ (hγl _) 0 h0I, hp.zero]
      have h2 : ∀ τ : Fin nE → ℕ, range (G.endPoint τ h₃.1 h₃.2) =
          (fun s => G.strip h₃.1 (if h₃.2 then 1 else 0, s)) '' range (cableCentre (τ h₃.1)) :=
        fun τ => by
          rw [← range_comp]
          rfl
      rw [hCL, h2, ← (hσ _ hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm).1, ← h2]
      intro x hx
      exact h1 ▸ hbelow x hx

end FurtherTheorems.GraphLikeBasis
