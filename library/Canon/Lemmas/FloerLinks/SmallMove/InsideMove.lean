/-
Small moves inside a disc, whatever lies outside.
-/
import Canon.Lemmas.FloerLinks.FlatMap.ProductPiece
import Canon.Lemmas.FloerLinks.SmallMove.MovedFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMoveTurns

/-!
# Small moves inside a disc

A fan motion that only moves some of the segments of a web, given in advance, has a trace foam as
soon as it moves their ends little enough and at no point with three segments moves some of them
only: the bound does not depend on the rest of the web.  In a disc this gives one bound for all
webs with the same segments inside; the foams are walls outside and one piece inside.

* `FloerLinks.SmallMove.norm_trackMap_sub_le`: how far a point of a moved segment gets.
* `FloerLinks.SmallMove.exists_movedFoam_of_segments`: one bound for given segments.
* `FloerLinks.SmallMove.exists_insideFoam`: one bound for all completions of what is in a disc.
* `FloerLinks.SmallMove.image_localPieces_downFoam_congr`: their pieces are the same.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks.SmallMove

set_option maxSynthPendingDepth 3

variable {Γ : PlaneWeb} {π : ℝ × ℝ ≃ ℝ × ℝ} {ψ : PlaneIsotopy}

/-- A point of a segment moved as a fan gets no further than five times as far as its ends. -/
theorem norm_trackMap_sub_le {a b : ℝ × ℝ}
    (hπ : ∀ s ∈ Icc (0 : ℝ) 1, π (lineMap a b s) = lineMap (π a) (π b) s)
    (hfan : MovesAsFan ψ (π a) (π b) (ψ.toFun 1 (π a)) (ψ.toFun 1 (π b))) {η : ℝ}
    (ha : ‖π a - a‖ ≤ η ∧ ‖ψ.toFun 1 (π a) - a‖ ≤ η)
    (hb : ‖π b - b‖ ≤ η ∧ ‖ψ.toFun 1 (π b) - b‖ ≤ η) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ‖trackMap π ψ (lineMap a b s, z) - (lineMap a b s, z)‖ ≤ 5 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans ha.1
  have hat : ∀ P ∈ Icc (0 : ℝ) 1, |fanHat (fanTime z) P| ≤ 1 := fun P hP => by
    have := abs_fanHat_sub_le (fanTime z) P 0
    rw [fanHat_zero_right (fanTime_mem z), sub_zero, sub_zero, abs_of_nonneg hP.1] at this
    linarith [hP.2]
  have two : ∀ {v : ℝ × ℝ}, ‖π v - v‖ ≤ η ∧ ‖ψ.toFun 1 (π v) - v‖ ≤ η →
      ∀ P ∈ Icc (0 : ℝ) 1, ‖fanHat (fanTime z) P • (ψ.toFun 1 (π v) - π v)‖ ≤ 2 * η := by
    intro v hv P hP
    rw [norm_smul, Real.norm_eq_abs]
    refine ((mul_le_mul_of_nonneg_right (hat P hP) (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
    have := norm_sub_le_norm_sub_add_norm_sub (ψ.toFun 1 (π v)) v (π v)
    rw [norm_sub_rev v (π v)] at this
    linarith [hv.1, hv.2]
  have hmid : ‖(1 - s) • (π a - a) + s • (π b - b)‖ ≤ η :=
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℝ × ℝ) η)
      (mem_closedBall_zero_iff.2 ha.1) (mem_closedBall_zero_iff.2 hb.1) (by linarith [hs.2]) hs.1
      (by ring))
  rw [trackMap_apply, hπ s hs, hfan z s hs, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _),
    show lineMap (π a) (π b) s + fanHat (fanTime z) (1 - s) • (ψ.toFun 1 (π a) - π a) +
        fanHat (fanTime z) s • (ψ.toFun 1 (π b) - π b) - lineMap a b s =
      ((1 - s) • (π a - a) + s • (π b - b)) +
        fanHat (fanTime z) (1 - s) • (ψ.toFun 1 (π a) - π a) +
          fanHat (fanTime z) s • (ψ.toFun 1 (π b) - π b) by
      simp only [lineMap_apply_module]; module,
    show 5 * η = η + 2 * η + 2 * η by ring]
  exact norm_add₃_le.trans (add_le_add (add_le_add hmid
    (two ha _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)) (two hb s hs))

/-- Vectors that follow the rule of the left hand are different. -/
theorem ne_of_leftHandOrder {d u v w : (ℝ × ℝ) × ℝ} (h : LeftHandOrder d u v w) :
    u ≠ v ∧ v ≠ w ∧ w ≠ u := by
  simp only [LeftHandOrder, RightHandOrder] at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [det3] at h <;>
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith

/-- **One bound for given segments.**  A fan motion has a trace foam if at every point with three
segments these are all given and have ends moved little enough, or all stand still. -/
theorem exists_movedFoam_of_segments {S : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hS : S.Finite) :
    ∃ η > 0, ∀ (Γ Δ₀ Δ₁ : PlaneWeb) (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy),
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s) →
      (∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
        (ψ.toFun 1 (π (Γ.head e)))) →
      (∀ (p : ℝ × ℝ) (e : Fin 3 → Fin Γ.numEdges), Function.Injective e →
        (∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
        (∀ a, (Γ.tail (e a), Γ.head (e a)) ∈ S ∧ ∀ v, v = Γ.tail (e a) ∨ v = Γ.head (e a) →
            ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η) ∨
          ∀ a v, v = Γ.tail (e a) ∨ v = Γ.head (e a) → π v = v ∧ ψ.toFun 1 v = v) →
      ∀ (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
        (h₁ : PlaneWeb.IsRenaming (π.trans (ψ.toFun 1).toEquiv) Γ Δ₁),
      ∃ W : FoamBetween Δ₀ Δ₁, IsTraceFoam ψ W ∧
        (∃ σ : Fin (IsSubdivision.refl Γ).downFoam.numTriangles ≃ Fin W.numTriangles, ∀ t,
          W.vertex (σ t) = trackMap π ψ ∘ (IsSubdivision.refl Γ).downFoam.vertex t ∧
            W.thickness (W.toFoam.facet (σ t)) = (IsSubdivision.refl Γ).downFoam.thickness
              ((IsSubdivision.refl Γ).downFoam.toFoam.facet t)) ∧
        ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁),
          (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
            (renameEquiv hΓ hΔ₁ h₁).toLinearMap.comp
              ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap := by
  classical
  -- the points over the ends and middles of the segments at the levels and between them
  let P : Set (ℝ × ℝ) := ⋃ u ∈ S, {u.1, u.2, (1 / 2 : ℝ) • (u.1 + u.2)}
  let Z : Set ℝ := range moveLevel ∪
    range fun l : Fin 3 => (moveLevel l.castSucc + moveLevel l.succ) / 2
  obtain ⟨η, hη, horder⟩ := exists_leftHandOrder_of_finite (K := P ×ˢ Z)
    ((hS.biUnion fun u _ => toFinite _).prod ((finite_range _).union (finite_range _)))
  refine ⟨η / 5, by positivity, fun Γ Δ₀ Δ₁ π ψ hlow hhigh hπ hfan hturn h₀ h₁ =>
    exists_movedFoam_of_order π ψ hlow hhigh hπ hfan (fun s hs => ?_) h₀ h₁⟩
  obtain ⟨l, p, e, r, hpr, hends, hapex⟩ := straightFoam_upright Γ s hs
  have hord := (IsSubdivision.refl Γ).downFoam.embedded.2.2.2 s hs
  set V := (IsSubdivision.refl Γ).downFoam.vertex
  set nx := (IsSubdivision.refl Γ).downFoam.prev
  have c₀ : V s.1 (s.2 + 2) = _ := hapex 0
  have c₁ : V (nx s).1 ((nx s).2 + 2) = _ := hapex 1
  have c₂ : V (nx (nx s)).1 ((nx (nx s)).2 + 2) = _ := hapex 2
  change LeftHandOrder (tail V s - head V s) (V s.1 (s.2 + 2) - head V s)
    (V (nx (nx s)).1 ((nx (nx s)).2 + 2) - head V s)
    (V (nx s).1 ((nx s).2 + 2) - head V s) at hord
  have hp : ∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a) := fun a =>
    (hpr a).elim (fun h => .inr h.1) fun h => .inl h.1
  have hinj : Function.Injective e := by
    obtain ⟨n₁, n₂, n₃⟩ := ne_of_leftHandOrder hord
    rw [c₀, c₂] at n₁
    rw [c₂, c₁] at n₂
    rw [c₁, c₀] at n₃
    have d₀₂ : e 0 ≠ e 2 := fun h => n₁ (by rw [h])
    have d₂₁ : e 2 ≠ e 1 := fun h => n₂ (by rw [h])
    have d₁₀ : e 1 ≠ e 0 := fun h => n₃ (by rw [h])
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab d₀₂
      | exact absurd hab d₀₂.symm
      | exact absurd hab d₂₁
      | exact absurd hab d₂₁.symm
      | exact absurd hab d₁₀
      | exact absurd hab d₁₀.symm
  have near : ∀ {ε : ℝ}, (∀ a v, v = Γ.tail (e a) ∨ v = Γ.head (e a) →
      ‖π v - v‖ ≤ ε ∧ ‖ψ.toFun 1 (π v) - v‖ ≤ ε) →
      (∀ a, ‖trackMap π ψ (Γ.segmentMiddle (e a),
            (moveLevel l.castSucc + moveLevel l.succ) / 2) -
          (Γ.segmentMiddle (e a), (moveLevel l.castSucc + moveLevel l.succ) / 2)‖ ≤ 5 * ε) ∧
        ∀ z, ‖trackMap π ψ (p, z) - (p, z)‖ ≤ 5 * ε := by
    intro ε hε
    have key : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
        ‖trackMap π ψ (lineMap (Γ.tail (e a)) (Γ.head (e a)) u, z) -
          (lineMap (Γ.tail (e a)) (Γ.head (e a)) u, z)‖ ≤ 5 * ε := fun a u hu z =>
      norm_trackMap_sub_le (hπ (e a)) (hfan (e a)) (hε a _ (.inl rfl)) (hε a _ (.inr rfl)) hu z
    refine ⟨fun a => ?_, fun z => ?_⟩
    · rw [show Γ.segmentMiddle (e a) = lineMap (Γ.tail (e a)) (Γ.head (e a)) (1 / 2 : ℝ) by
        simp only [PlaneWeb.segmentMiddle, lineMap_apply_module]; module]
      exact key a _ ⟨by norm_num, by norm_num⟩ _
    · rcases hp 0 with h | h <;> rw [h]
      · simpa using key 0 0 ⟨le_rfl, zero_le_one⟩ z
      · simpa using key 0 1 ⟨zero_le_one, le_rfl⟩ z
  have hth : (tail V s = (p, moveLevel l.castSucc) ∧ head V s = (p, moveLevel l.succ)) ∨
      (tail V s = (p, moveLevel l.succ) ∧ head V s = (p, moveLevel l.castSucc)) :=
    Sym2.eq_iff.1 hends
  rcases hturn p e hinj hp with hall | hfix
  · have hclose := near (ε := η / 5) fun a v hv =>
      ⟨((hall a).2 v hv).1.le, ((hall a).2 v hv).2.le⟩
    have hend : p ∈ P := by
      refine mem_iUnion₂.2 ⟨_, (hall 0).1, ?_⟩
      rcases hp 0 with h | h <;> simp [h]
    have hmid : ∀ a, Γ.segmentMiddle (e a) ∈ P := fun a =>
      mem_iUnion₂.2 ⟨_, (hall a).1, .inr (.inr (by
        simp only [PlaneWeb.segmentMiddle]; exact mem_singleton_iff.2 (by module)))⟩
    have hz : ∀ m, moveLevel m ∈ Z := fun m => .inl ⟨m, rfl⟩
    have five : 5 * (η / 5) = η := by ring
    obtain ⟨mt, mh, dt, dh⟩ : tail V s ∈ P ×ˢ Z ∧ head V s ∈ P ×ˢ Z ∧
        ‖trackMap π ψ (tail V s) - tail V s‖ ≤ η ∧ ‖trackMap π ψ (head V s) - head V s‖ ≤ η := by
      rcases hth with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
        exact ⟨⟨hend, hz _⟩, ⟨hend, hz _⟩, (hclose.2 _).trans_eq five,
          (hclose.2 _).trans_eq five⟩
    have m : ∀ a, (Γ.segmentMiddle (e a), (moveLevel l.castSucc + moveLevel l.succ) / 2) ∈
        P ×ˢ Z := fun a => ⟨hmid a, .inr ⟨l, rfl⟩⟩
    refine horder ![tail V s, head V s, V s.1 (s.2 + 2), V (nx (nx s)).1 ((nx (nx s)).2 + 2),
      V (nx s).1 ((nx s).2 + 2)] (fun i => ?_) hord
      ![trackMap π ψ (tail V s), trackMap π ψ (head V s), trackMap π ψ (V s.1 (s.2 + 2)),
        trackMap π ψ (V (nx (nx s)).1 ((nx (nx s)).2 + 2)),
        trackMap π ψ (V (nx s).1 ((nx s).2 + 2))] (fun i => ?_)
    · rw [c₀, c₁, c₂]
      fin_cases i
      exacts [mt, mh, m 0, m 2, m 1]
    · rw [c₀, c₁, c₂]
      fin_cases i
      exacts [dt, dh, (hclose.1 0).trans_eq five, (hclose.1 2).trans_eq five,
        (hclose.1 1).trans_eq five]
  · have hclose := near (ε := 0) fun a v hv => by
      obtain ⟨h, h'⟩ := hfix a v hv
      simp [h, h']
    have fix₁ : ∀ a, trackMap π ψ (Γ.segmentMiddle (e a),
        (moveLevel l.castSucc + moveLevel l.succ) / 2) =
          (Γ.segmentMiddle (e a), (moveLevel l.castSucc + moveLevel l.succ) / 2) := fun a =>
      sub_eq_zero.1 (norm_le_zero_iff.1 ((hclose.1 a).trans_eq (mul_zero 5)))
    have fix₂ : ∀ z, trackMap π ψ (p, z) = (p, z) := fun z =>
      sub_eq_zero.1 (norm_le_zero_iff.1 ((hclose.2 z).trans_eq (mul_zero 5)))
    rw [c₀, c₁, c₂] at hord ⊢
    rcases hth with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      · rw [ht, hh] at hord ⊢
        rw [fix₁, fix₁, fix₁, fix₂, fix₂]
        exact hord

/-- A map that fixes what is off the interior of a set keeps it. -/
theorem mem_iff_of_fixes {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} (hg : Function.Injective g)
    (hfix : ∀ x ∉ interior U, g x = x) (x : ℝ × ℝ) : g x ∈ U ↔ x ∈ U := by
  by_cases hx : x ∈ interior U
  · refine iff_of_true ?_ (interior_subset hx)
    by_contra hout
    rw [hg (hfix (g x) fun h => hout (interior_subset h))] at hout
    exact hout (interior_subset hx)
  · rw [hfix x hx]

/-- A piece moved by one motion is one piece in all webs with the same segments inside. -/
theorem image_localPieces_downFoam_congr {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb}
    (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    (h : innerSegments U Γ = innerSegments U Γ') (φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) :
    (fun q => (φ ∘ q.1, q.2)) '' localPieces U (IsSubdivision.refl Γ).downFoam =
      (fun q => (φ ∘ q.1, q.2)) '' localPieces U (IsSubdivision.refl Γ').downFoam := by
  rw [(localPieces_downFoam_subset hΓ h.le).antisymm (localPieces_downFoam_subset hΓ' h.ge)]

/-- **One bound for all completions of what is in a disc.**  A fan motion that fixes what is off
the interior of the disc and moves the ends inside little enough has a trace foam that is walls
outside and the moved straight piece inside, for every web with these segments inside and at most
two segments at a point of the rim. -/
theorem exists_insideFoam {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    {S : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℕ)} (hS : S.Finite) :
    ∃ η > 0, ∀ (Γ Δ : PlaneWeb) (ψ : PlaneIsotopy),
      IsClearOutside U Γ → innerSegments U Γ ⊆ S →
      (∀ p ∈ U, p ∉ interior U → ∀ e : Fin 3 → Fin Γ.numEdges, Function.Injective e →
        ¬∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, MovesAsFan ψ (Γ.tail e) (Γ.head e) (ψ.toFun 1 (Γ.tail e)) (ψ.toFun 1 (Γ.head e))) →
      (∀ z, ∀ x ∉ interior U, ψ.toFun z x = x) →
      (∀ e, Γ.tail e ∈ U → Γ.head e ∈ U →
        ‖ψ.toFun 1 (Γ.tail e) - Γ.tail e‖ < η ∧ ‖ψ.toFun 1 (Γ.head e) - Γ.head e‖ < η) →
      ∀ (h₀ : PlaneWeb.IsRenaming (Equiv.refl _) Γ Γ)
        (h₁ : PlaneWeb.IsRenaming ((Equiv.refl _).trans (ψ.toFun 1).toEquiv) Γ Δ),
      ∃ W : FoamBetween Γ Δ, IsTraceFoam ψ W ∧ IsWallsOutside U W ∧
        localPieces U W = (fun q => (trackMap (Equiv.refl _) ψ ∘ q.1, q.2)) ''
          localPieces U (IsSubdivision.refl Γ).downFoam ∧
        ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ : IsDualWeb N Δ),
          (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΓ h₀).toLinearMap =
            (renameEquiv hΓ hΔ h₁).toLinearMap.comp
              ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap := by
  obtain ⟨η, hη, hfoam⟩ := exists_movedFoam_of_segments (hS.image fun u => (u.1, u.2.1))
  refine ⟨η, hη, fun Γ Δ ψ hclear hsub hrim hlow hhigh hfan hfix hsmall h₀ h₁ => ?_⟩
  -- a point with three segments has all of them inside, or all standing still
  have hturn : ∀ (p : ℝ × ℝ) (e : Fin 3 → Fin Γ.numEdges), Function.Injective e →
      (∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
      (∀ a, (Γ.tail (e a), Γ.head (e a)) ∈ (fun u => (u.1, u.2.1)) '' S ∧
          ∀ v, v = Γ.tail (e a) ∨ v = Γ.head (e a) →
            ‖(Equiv.refl (ℝ × ℝ)) v - v‖ < η ∧
              ‖ψ.toFun 1 ((Equiv.refl (ℝ × ℝ)) v) - v‖ < η) ∨
        ∀ a v, v = Γ.tail (e a) ∨ v = Γ.head (e a) →
          (Equiv.refl (ℝ × ℝ)) v = v ∧ ψ.toFun 1 v = v := by
    intro p e he hp
    by_cases hp' : p ∈ interior U
    · refine .inl fun a => ?_
      obtain ⟨ht, hh⟩ := (hclear (e a)).resolve_right fun h => Set.eq_empty_iff_forall_notMem.1
        h.1 p ⟨(hp a).elim (fun q => q ▸ left_mem_segment ℝ _ _)
          (fun q => q ▸ right_mem_segment ℝ _ _), hp'⟩
      refine ⟨⟨_, hsub ⟨_, ht, hh, rfl⟩, rfl⟩, fun v hv => ⟨by simpa using hη, ?_⟩⟩
      rcases hv with rfl | rfl
      exacts [(hsmall _ ht hh).1, (hsmall _ ht hh).2]
    · refine .inr fun a v hv => ⟨rfl, ?_⟩
      have hpU : p ∉ U := fun h => hrim p h hp' e he hp
      obtain ⟨hemp, -⟩ := (hclear (e a)).resolve_left fun h =>
        hpU ((hp a).elim (fun q => q ▸ h.1) fun q => q ▸ h.2)
      refine hfix 1 v fun hv' => Set.eq_empty_iff_forall_notMem.1 hemp v ⟨?_, hv'⟩
      rcases hv with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨W, hW, ⟨σ, hσ⟩, hmap⟩ := hfoam Γ Γ Δ (Equiv.refl _) ψ hlow hhigh (fun _ _ _ => rfl)
    hfan hturn h₀ h₁
  have hmem : ∀ v : (ℝ × ℝ) × ℝ, (trackMap (Equiv.refl _) ψ v).1 ∈ U ↔ v.1 ∈ U := fun v =>
    mem_iff_of_fixes (ψ.toFun v.2).injective (hfix v.2) v.1
  obtain ⟨hwalls, hcover⟩ := isWallsOutside_downFoam hU hclear
  refine ⟨W, hW, ⟨fun t ht => ?_, ?_⟩, ?_, fun N hΓ hΔ => hmap N hΓ hΓ hΔ⟩
  · obtain ⟨t, rfl⟩ := σ.surjective t
    obtain ⟨i, hi⟩ := ht
    rw [(hσ t).1] at hi ⊢
    have hout := hwalls t ⟨i, mt (hmem _).2 hi⟩
    have hstill : trackMap (Equiv.refl _) ψ ∘ (IsSubdivision.refl Γ).downFoam.vertex t =
        (IsSubdivision.refl Γ).downFoam.vertex t := funext fun k => by
      obtain ⟨⟨-, hk⟩, -⟩ := hout (subset_convexHull ℝ _ (mem_range_self k))
      exact Prod.ext (hfix _ _ hk) rfl
    rw [hstill]
    exact hout
  · rintro ⟨x, z⟩ ⟨⟨hx, hx'⟩, hz⟩
    rw [hW.2]
    exact ⟨hz, x, hx, hfix z x fun h => hx' (interior_subset h)⟩
  · ext q
    constructor
    · rintro ⟨t, r, hall, h₁, h₂⟩
      obtain ⟨t, rfl⟩ := σ.surjective t
      rw [(hσ t).1] at hall h₁
      refine ⟨(fun i => (IsSubdivision.refl Γ).downFoam.vertex t (i + r), _),
        ⟨t, r, fun i => (hmem _).1 (hall i), rfl, rfl⟩, Prod.ext h₁.symm ?_⟩
      exact ((hσ t).2.symm.trans h₂.symm)
    · rintro ⟨q, ⟨t, r, hall, h₁, h₂⟩, rfl⟩
      refine ⟨σ t, r, fun i => ?_, ?_, h₂.trans (hσ t).2.symm⟩
      · rw [(hσ t).1]
        exact (hmem _).2 (hall i)
      · show trackMap (Equiv.refl _) ψ ∘ q.1 = _
        rw [(hσ t).1, h₁]
        rfl

end FloerLinks.SmallMove
