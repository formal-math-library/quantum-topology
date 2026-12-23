import Canon.Bridge.Proofs.Manifold3.CoreExterior.SolidTorus
import Canon.KnotFloer.Proofs.Fibred.PairStep
import Canon.Lemmas.FloerApplications.FibredDetection.GroupCocycle
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.GermsOfLoop
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ParallelUnknot
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TorusCurve

/-!
# Sutures parallel to a knot outside

A suture of a piece of the three-sphere may be parallel, outside the piece, to a knot.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsCoreParallel`

## Main results

* `FurtherTheorems.ZeroSurgery.IsCoreParallel.isUnknotInSphere`: the knot is an unknot if it is
  null-homotopic outside the piece.
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_winds_once`: a curve along the core of a solid torus
  is onto.
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured FarFloer.FibredDetection
open Manifold3.CoreExterior
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {P : Piece SphereThree} {f : Circle × ℂ → SphereThree} {w : ℂ}
  {τ : SolidTorus → SphereThree}

/-- A solid torus bounded by the edge of a piece of the sphere is the piece or the closed
outside. -/
theorem range_eq_side_or (hτ : IsTube τ) (hedge : τ '' range SolidTorus.boundaryMap = P.edge)
    (hpos : ∃ x, 0 < P.height x) (hneg : ∃ x, P.height x < 0) :
    range τ = P.side ∨ range τ = {x | P.height x ≤ 0} := by
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hO := isPreconnected_openPart.image τ hτ.isEmbedding.continuous.continuousOn
  have hC := isPreconnected_compl_range hτ
  rw [← range_diff_image_openPart hτ] at hedge
  have hsides {S : Set SphereThree} (hS : IsPreconnected S) (hd : ∀ x ∈ S, x ∉ P.edge) :
      S ⊆ {x | 0 < P.height x} ∨ S ⊆ {x | P.height x < 0} :=
    hS.subset_or_subset (isOpen_lt continuous_const P.continuous_height)
      (isOpen_lt P.continuous_height continuous_const)
      (disjoint_left.2 fun x (h : 0 < P.height x) (h' : P.height x < 0) => lt_asymm h h')
      fun x hx => (lt_or_gt_of_ne (hd x hx)).symm
  have hC' := hsides hC fun x hx h => hx (hedge.ge h).1
  rcases hsides hO fun x hx h => (hedge.ge h).2 hx with h | h
  · have hsub : {x | P.height x < 0} ⊆ (range τ)ᶜ := fun x hx hr => by
      by_cases hxO : x ∈ τ '' SolidTorus.openPart
      · exact lt_asymm (show P.height x < 0 from hx) (h hxO)
      · exact (show P.height x < 0 from hx).ne (hedge.le ⟨hr, hxO⟩)
    obtain ⟨x, hx⟩ := hneg
    have hC'' := hC'.resolve_left fun h' => lt_asymm hx (h' (hsub hx))
    exact .inl (ext fun y => ⟨fun hy => show 0 ≤ P.height y from not_lt.1 fun h' => hsub h' hy,
      fun (hy : 0 ≤ P.height y) => by_contra fun h' => (hC'' h').not_ge hy⟩)
  · have hsub : {x | 0 < P.height x} ⊆ (range τ)ᶜ := fun x hx hr => by
      by_cases hxO : x ∈ τ '' SolidTorus.openPart
      · exact lt_asymm (show 0 < P.height x from hx) (h hxO)
      · exact (show 0 < P.height x from hx).ne' (hedge.le ⟨hr, hxO⟩)
    obtain ⟨x, hx⟩ := hpos
    have hC'' := hC'.resolve_right fun h' => lt_asymm hx (h' (hsub hx))
    exact .inr (ext fun y => ⟨fun hy => show P.height y ≤ 0 from not_lt.1 fun h' => hsub h' hy,
      fun (hy : P.height y ≤ 0) => by_contra fun h' => (hC'' h').not_ge hy⟩)

/-- A null-homologous closed curve in a solid torus is null-homotopic. -/
theorem nullhomotopic_of_isNullHomologousCurve_solidTorus (c : C(Circle, SolidTorus))
    (h : IsNullHomologousCurve c) : c.Nullhomotopic := by
  let g : C(Circle, Circle) := ContinuousMap.fst.comp c
  have hg : curveClass g = 1 := by
    refine (Circle.fundamentalGroupEquiv (g 1)).injective ?_
    have := congrArg (Abelianization.lift (Circle.fundamentalGroupEquiv (g 1)).toMonoidHom)
      (show Abelianization.of (curveClass g) = 1 from h.comp ContinuousMap.fst)
    simpa using this
  obtain ⟨y, hy⟩ := nullhomotopic_of_curveClass_eq_one g hg
  let core : C(Circle, SolidTorus) := ⟨SolidTorus.core, by unfold SolidTorus.core; fun_prop⟩
  have hmem (p : I × Circle) : (p.1 : ℝ) • ((c p.2).2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact mul_le_one₀ p.1.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (c p.2).2.2)
  have hc : (core.comp g).Homotopic c :=
    ⟨⟨⟨fun p => ((c p.2).1, ⟨_, hmem p⟩), by fun_prop⟩,
      fun z => Prod.ext rfl (Subtype.ext (by simp [core, SolidTorus.core])),
      fun z => Prod.ext rfl (Subtype.ext (by simp))⟩⟩
  exact ⟨core y, hc.symm.trans ((ContinuousMap.Homotopic.refl core).comp hy)⟩

/-- A path connected subset that is onto on fundamental groups is onto on fundamental groupoids. -/
private theorem isGroupoidOnto_of_surjective_map {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (hA : IsPathConnected A) (hB : IsPathConnected B) (o : A)
    (h : Surjective (FundamentalGroup.map (ContinuousMap.inclusion hAB) o)) :
    IsGroupoidOnto A B where
  subset := hAB
  joined b hb := ⟨o, o.2, (hB.joinedIn b hb o (hAB o.2)).somePath, JoinedIn.somePath_mem _⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨Φ, hΦ, hΦl, -, hΦh⟩ := exists_isCocycleOn_fundamentalGroup hB (hAB o.2)
    let c := (hA.joinedIn o o.2 a ha).somePath
    let d := (hA.joinedIn o o.2 a' ha').somePath
    have hc : ∀ t, c t ∈ A := JoinedIn.somePath_mem _
    have hd : ∀ t, d t ∈ A := JoinedIn.somePath_mem _
    obtain ⟨g, hg⟩ := h (Φ _ _ c * Φ _ _ p * (Φ _ _ d)⁻¹)⁻¹
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    let l' : Path (o : X) o := l.map continuous_subtype_val
    have hl' : ∀ t, l' t ∈ A := fun t => (l t).2
    have hv : Φ _ _ l' = Φ _ _ c * Φ _ _ p * (Φ _ _ d)⁻¹ := by
      rw [hΦl l' fun t => hAB (hl' t), inv_eq_iff_eq_inv]
      refine Eq.trans ?_ hg
      rw [show g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) from
        congrArg FundamentalGroup.fromPath hl.symm]
      rfl
    have hq := Path.trans_mem (Path.symm_mem hc) (Path.trans_mem hl' hd)
    refine ⟨c.symm.trans (l'.trans d), hq, hΦh _ _ hp (fun t => hAB (hq t)) ?_⟩
    have hcB := fun t => hAB (hc t)
    have hdB := fun t => hAB (hd t)
    have hlB := fun t => hAB (hl' t)
    rw [hΦ.1 _ _ (Path.symm_mem hcB) (Path.trans_mem hlB hdB), hΦ.1 _ _ hlB hdB, hΦ.symm c hcB, hv]
    group

/-- A path connected set in an open solid torus with a closed curve that runs once along the core is
onto on fundamental groupoids. -/
theorem isGroupoidOnto_of_winds_once {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsEmbedding τ) {G : Set X} (hG : IsPathConnected G)
    (hB : IsPathConnected (τ '' SolidTorus.openPart)) (hsub : G ⊆ τ '' SolidTorus.openPart)
    (l : C(Circle, SolidTorus)) (hl : ∀ z, τ (l z) ∈ G) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hw : (ContinuousMap.fst.comp l).Homotopic ⟨(· ^ n), continuous_zpow n⟩) :
    IsGroupoidOnto G (τ '' SolidTorus.openPart) := by
  set B := τ '' SolidTorus.openPart with hBdef
  let T : SolidTorus ≃ₜ range τ := hτ.toHomeomorph
  let q : C(B, SolidTorus) := ⟨fun x => T.symm ⟨x, image_subset_range _ _ x.2⟩, by fun_prop⟩
  have hq (x : B) : τ (q x) = x := congrArg Subtype.val (T.apply_symm_apply _)
  have hqp (p : SolidTorus) (hp : τ p ∈ B) : q ⟨τ p, hp⟩ = p := hτ.injective (hq _)
  have hqo (x : B) : ‖((q x).2 : ℂ)‖ < 1 := by
    obtain ⟨_, p, hp, rfl⟩ := x
    exact (congrArg (fun u : SolidTorus => ‖(u.2 : ℂ)‖) (hqp p ⟨p, hp, rfl⟩)).trans_lt hp
  have hmem (p : I × B) : ‖(p.1 : ℝ) • ((q p.2).2 : ℂ)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt (hqo _)
  let s : C(Circle, B) := ⟨fun z => ⟨τ (SolidTorus.core z), _, by
    simp [SolidTorus.openPart, SolidTorus.core], rfl⟩, (hτ.continuous.comp (by
      unfold SolidTorus.core; fun_prop)).subtype_mk _⟩
  let r : C(B, Circle) := ContinuousMap.fst.comp q
  have hs : (s.comp r).Homotopic (ContinuousMap.id B) :=
    ⟨⟨⟨fun p => ⟨τ ((q p.2).1, ⟨_, mem_closedBall_zero_iff.2 (hmem p).le⟩), _, hmem p, rfl⟩,
      (hτ.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun x => Subtype.ext (congrArg τ (Prod.ext rfl (Subtype.ext (by simp [SolidTorus.core])))),
      fun x => by
        refine Subtype.ext (Eq.trans (congrArg τ ?_) (hq x))
        exact Prod.ext rfl (Subtype.ext (by simp))⟩⟩
  let pw : C(Circle, Circle) := ⟨(· ^ n), continuous_zpow n⟩
  have hpw : pw.comp pw = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
    rcases hn with rfl | rfl <;> simp [pw]
  let l' : C(Circle, G) := ⟨fun z => ⟨τ (l z), hl z⟩,
    (hτ.continuous.comp l.continuous).subtype_mk _⟩
  let i : C(G, B) := ContinuousMap.inclusion hsub
  have hil : (i.comp l').Homotopic (s.comp pw) := by
    have h1 : (s.comp (r.comp (i.comp l'))).Homotopic (i.comp l') :=
      hs.comp (ContinuousMap.Homotopic.refl (i.comp l'))
    have h2 : r.comp (i.comp l') = ContinuousMap.fst.comp l :=
      ContinuousMap.ext fun z => congrArg Prod.fst (hqp (l z) _)
    rw [h2] at h1
    exact h1.symm.trans ((ContinuousMap.Homotopic.refl s).comp hw)
  have hg : (i.comp (l'.comp (pw.comp r))).Homotopic (ContinuousMap.id B) := by
    have h1 : (i.comp (l'.comp (pw.comp r))).Homotopic ((s.comp pw).comp (pw.comp r)) :=
      hil.comp (ContinuousMap.Homotopic.refl (pw.comp r))
    have h2 : (s.comp pw).comp (pw.comp r) = s.comp r := by
      rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc pw pw r, hpw, ContinuousMap.id_comp]
    exact (h2 ▸ h1).trans hs
  exact isGroupoidOnto_of_surjective_map hsub hG hB _
    (FundamentalGroup.map_surjective_of_homotopic_id hg (s 1))

/-- The curve `f (·, w)` is a suture of the piece, parallel to the core of the open solid torus `f`
outside the piece. -/
structure IsCoreParallel (P : Piece SphereThree) (f : Circle × ℂ → SphereThree) (w : ℂ) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  ne_zero : w ≠ 0
  mem_sutures : ∀ z, f (z, w) ∈ P.sutures
  notMem_side : ∀ z, ∀ s ∈ Ico (0 : ℝ) 1, f (z, s • w) ∉ P.side
  height_pos : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ z, 0 < P.height (f (z, s • w))

/-- If the core is null-homotopic in the closed outside of the piece, it is an unknot. -/
theorem IsCoreParallel.isUnknotInSphere (h : IsCoreParallel P f w)
    (c : C(Circle, {x | P.height x ≤ 0})) (hc : ∀ z, (c z : SphereThree) = f (z, 0))
    (hn : c.Nullhomotopic) : IsUnknotInSphere (range fun z => f (z, 0)) := by
  obtain ⟨s, hs, hs1, hs2⟩ := (h.height_pos.and (Ioo_mem_nhdsGT one_lt_two)).exists
  have hmem (t : I) (z : Circle) : P.height (f (z, ((t : ℝ) * (s / 2)) • w)) ≤ 0 :=
    (not_le.1 (h.notMem_side z _ ⟨by have := t.2.1; positivity, by nlinarith [t.2.1, t.2.2]⟩)).le
  have hf := h.isOpenEmbedding.continuous
  refine isUnknotInSphere_of_nullhomotopic_parallel h.isOpenEmbedding
    (smul_ne_zero (by positivity : s ≠ 0) h.ne_zero) (A := {x | P.height x ≤ 0})
    (fun z => (hs z).not_ge) ⟨fun z => ⟨f (z, ((1 : I) * (s / 2) : ℝ) • w), hmem 1 z⟩, by fun_prop⟩
    (fun z => ?_) ?_
  · show f (z, ((1 : ℝ) * (s / 2)) • w) = f (z, s • w / 2)
    congr 2
    rw [one_mul, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  · obtain ⟨y, hy⟩ := hn
    refine ⟨y, ContinuousMap.Homotopic.trans (.symm ⟨⟨⟨fun p => ⟨_, hmem p.1 p.2⟩, by fun_prop⟩,
      fun z => Subtype.ext ?_, fun z => rfl⟩⟩) hy⟩
    show f (z, (((0 : I) : ℝ) * (s / 2)) • w) = _
    simp [hc]

end FurtherTheorems.ZeroSurgery
