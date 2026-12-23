/-
Existence of mapping cylinders for diffeomorphisms which keep the rays of the framing vectors.
-/
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Links.CGP.PointScaling

/-!
# Mapping cylinders of diffeomorphisms which keep rays

A diffeomorphism of decorated surfaces which carries the framing vectors of the marked points only
to positive multiples of the framing vectors of the target has a mapping cylinder too: it is
isotopic, by scalings of the tangent planes at the marked points, to one which carries the vectors
exactly.

## Main results

* `Published.Links.exists_isMappingCylinder_of_rays`: existence.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set

noncomputable section

namespace Published.Links

open CGP CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- **Existence of mapping cylinders, vectors up to positive factors.**  An orientation-preserving
diffeomorphism `f` of the surfaces of two decorated surfaces which carries base points to base
points, pulls the class of the second back to that of the first and carries the marked points of
the first onto those of the second, with sign, colour and degree and with the framing vectors up to
positive factors, has a mapping cylinder. -/
theorem exists_isMappingCylinder_of_rays
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hmarks : ∀ p ∈ S.marks, ∃ q ∈ S'.marks, q.pt = f p.pt ∧ q.positive = p.positive ∧
      q.colour = p.colour ∧ q.degree = p.degree ∧
      ∃ a : ℝ, 0 < a ∧ (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : E2) = a • (q.vec : E2))
    (hsurj : ∀ q ∈ S'.marks, ∃ p ∈ S.marks, f p.pt = q.pt)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass) :
    ∃ M : DecoratedCobordism S S', M.IsMappingCylinder f := by
  obtain ⟨n, hn⟩ : ∃ n, {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks}.ncard ≤ n := ⟨_, le_rfl⟩
  induction n generalizing f with
  | zero =>
    have hfin : {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks}.Finite :=
      S.finite_marks.subset (sep_subset _ _)
    have hall : ∀ p ∈ S.marks, MarkedPoint.map f p ∈ S'.marks := fun p hp => by
      by_contra hne
      have h : p ∈ {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks} := ⟨hp, hne⟩
      rw [(ncard_eq_zero hfin).1 (Nat.le_zero.1 hn)] at h
      exact h
    refine exists_isMappingCylinder f hf hbase ?_ hclass
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hall p hp
    · intro hq
      obtain ⟨p, hp, hpq⟩ := hsurj q hq
      exact ⟨p, hp, S'.injOn_pt (hall p hp) hq hpq⟩
  | succ n ih =>
    by_cases hbad : ∃ p₀ ∈ S.marks, MarkedPoint.map f p₀ ∉ S'.marks
    swap
    · push Not at hbad
      exact ih f hf hbase hmarks hsurj hclass (by
        rw [show {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks} = ∅ from
          eq_empty_of_forall_notMem fun p hp => hp.2 (hbad p hp.1), ncard_empty]
        exact Nat.zero_le _)
    obtain ⟨p₀, hp₀, hne₀⟩ := hbad
    obtain ⟨q₀, hq₀, hpt₀, hpos₀, hcol₀, hdeg₀, a, ha, hvec₀⟩ := hmarks p₀ hp₀
    obtain ⟨-, -, ⟨e, he, hes, heo, he0, -, -⟩, -⟩ := S'.exists_loop q₀ hq₀
    have hbij : ∀ z, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) e z) := fun z => by
      obtain ⟨A, hA, -⟩ := heo z
      have h : ⇑A = mfderiv (𝓡 2) (𝓡 2) e z := funext hA
      exact h ▸ A.bijective
    obtain ⟨H, hHo, hHs, hH0, hHQ, hHe, α, hα, hα1, hHv⟩ :=
      exists_scaling_isotopy S'.surface.orientation he.injective hes hbij
        (Q := (MarkedPoint.pt '' S'.marks \ {q₀.pt}) ∪ range S'.base)
        (((S'.finite_marks.image _).subset sdiff_subset).union (finite_range _))
        (by
          rw [he0]
          rintro (h | ⟨i, hi⟩)
          · exact h.2 rfl
          · exact S'.base_notMem i ⟨q₀, hq₀, hi.symm⟩) ha
    rw [he0] at hHe hHv
    -- what the isotopy does at the marked points
    have hnear : ∀ t, ∀ q ∈ S'.marks, q ≠ q₀ → ∀ᶠ y in 𝓝 q.pt, H t y = y := fun t q hq hne =>
      hHQ t _ (Or.inl ⟨⟨q, hq, rfl⟩, fun h => hne (S'.injOn_pt hq hq₀ h)⟩)
    have hfix : ∀ t, ∀ q ∈ S'.marks, H t q.pt = q.pt := fun t q hq => by
      by_cases h : q = q₀
      · rw [h, hHe]
      · exact (hnear t q hq h).self_of_nhds
    have hscale : ∀ t, ∀ q ∈ S'.marks, ∃ c : ℝ, 0 < c ∧ (q = q₀ → c = α t) ∧ (q ≠ q₀ → c = 1) ∧
        (mfderiv (𝓡 2) (𝓡 2) (H t) q.pt q.vec : E2) = c • (q.vec : E2) := fun t q hq => by
      by_cases h : q = q₀
      · subst h
        exact ⟨α t, hα t, fun _ => rfl, fun h => absurd rfl h, hHv t q.vec⟩
      · refine ⟨1, one_pos, fun h' => absurd h' h, fun _ => rfl, ?_⟩
        have e : ⇑(H t) =ᶠ[𝓝 q.pt] id := hnear t q hq h
        rw [e.mfderiv_eq, mfderiv_id, one_smul]
        rfl
    have hHb : ∀ t i, H t (S'.base i) = S'.base i := fun t i =>
      (hHQ t _ (Or.inr ⟨i, rfl⟩)).self_of_nhds
    -- the corrected diffeomorphism
    let g := f.trans (H 1).symm
    have hHg : ∀ x, H 1 (g x) = f x := fun x => (H 1).apply_symm_apply (f x)
    have hgpt : ∀ p, ∀ q ∈ S'.marks, q.pt = f p → g p = q.pt := fun p q hq h =>
      (H 1).injective ((hHg p).trans (h.symm.trans (hfix 1 q hq).symm))
    have hgvec : ∀ p ∈ S.marks, ∀ q ∈ S'.marks, q.pt = f p.pt → ∀ b c : ℝ, 0 < c →
        (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : E2) = b • (q.vec : E2) →
        (mfderiv (𝓡 2) (𝓡 2) (H 1) q.pt q.vec : E2) = c • (q.vec : E2) →
        (mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec : E2) = (b / c) • (q.vec : E2) := by
      intro p hp q hq hpq b c hc hb hc'
      have h1 := DFunLike.congr_fun (mfderiv_comp p.pt ((H 1).mdifferentiable (by simp) (g p.pt))
        (g.mdifferentiable (by simp) p.pt)) p.vec
      rw [show H 1 ∘ g = f from funext hHg] at h1
      have key : ∀ x : S'.surface.carrier, x = q.pt → ∀ v w : E2,
          (mfderiv (𝓡 2) (𝓡 2) (H 1) x v : E2) = mfderiv (𝓡 2) (𝓡 2) (H 1) q.pt w → v = w := by
        rintro _ rfl v w h
        exact ((H 1).mfderivToContinuousLinearEquiv (by simp) q.pt).injective h
      refine key (g p.pt) (hgpt _ q hq hpq) _ _ (h1.symm.trans (hb.trans ?_))
      refine Eq.trans ?_ (map_smul (mfderiv (𝓡 2) (𝓡 2) (H 1) q.pt) (b / c) q.vec).symm
      refine Eq.trans ?_ (congrArg (fun v : E2 => (b / c) • v) hc').symm
      have hs : ∀ v : E2, b • v = (b / c) • c • v := fun v => by
        rw [smul_smul, div_mul_cancel₀ _ hc.ne']
      exact hs q.vec
    have hgmap : ∀ p ∈ S.marks, ∀ q ∈ S'.marks, q.pt = f p.pt → q.positive = p.positive →
        q.colour = p.colour → q.degree = p.degree → ∀ c : ℝ, 0 < c →
        (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : E2) = c • (q.vec : E2) →
        (mfderiv (𝓡 2) (𝓡 2) (H 1) q.pt q.vec : E2) = c • (q.vec : E2) →
        MarkedPoint.map g p = q := by
      intro p hp q hq h1 h2 h3 h4 c hc hf' hH'
      refine MarkedPoint.ext_of (hgpt _ q hq h1) h2.symm (heq_of_eq ?_) h3.symm h4.symm
      refine (hgvec p hp q hq h1 c c hc hf' hH').trans ?_
      have hs : ∀ v : E2, (c / c) • v = v := fun v => by rw [div_self hc.ne', one_smul]
      exact hs q.vec
    have hray : ∀ t, ∀ q ∈ S'.marks, ∃ c : ℝ, 0 < c ∧
        mfderiv (𝓡 2) (𝓡 2) (H t) q.pt q.vec = c • q.vec := fun t q hq => by
      obtain ⟨c, hc, -, -, h⟩ := hscale t q hq
      exact ⟨c, hc, h⟩
    obtain ⟨I, hI⟩ := exists_isMappingCylinder_refl S'
    have hHclass := (hI.trans_isotopy H hHs hH0 hfix hray (Or.inl hHb)).isPullbackOn
    have hgbase : ∀ i, g (S.base i) ∈ range S'.base := fun i => by
      obtain ⟨j, hj⟩ := hbase i
      exact ⟨j, (H 1).injective ((hHb 1 j).trans (hj.trans (hHg _).symm))⟩
    have hgpts : ∀ x ∉ MarkedPoint.pt '' S.marks, g x ∉ MarkedPoint.pt '' S'.marks := by
      rintro x hx ⟨q, hq, hqx⟩
      obtain ⟨p, hp, hpq⟩ := hsurj q hq
      exact hx ⟨p, hp, g.injective ((hgpt _ q hq hpq.symm).trans hqx)⟩
    have hgo : S.surface.orientation.Preserves S'.surface.orientation ((H 1).symm ∘ f) :=
      Manifold.Orientation.Preserves.comp (hHo 1).diffeomorph_symm hf
        ((H 1).symm.mdifferentiable (by simp)) (f.mdifferentiable (by simp))
    obtain ⟨M, hM⟩ := ih g hgo hgbase
      (fun p hp => by
        obtain ⟨q, hq, h1, h2, h3, h4, b, hb, h5⟩ := hmarks p hp
        obtain ⟨c, hc, -, -, hc'⟩ := hscale 1 q hq
        exact ⟨q, hq, (hgpt _ q hq h1).symm, h2, h3, h4, b / c, div_pos hb hc,
          hgvec p hp q hq h1 b c hc h5 hc'⟩)
      (fun q hq => by
        obtain ⟨p, hp, hpq⟩ := hsurj q hq
        exact ⟨p, hp, hgpt _ q hq hpq.symm⟩)
      (hclass.of_comp hHclass (fun x _ => hHg x) g.continuous hgpts (by
        rintro x ⟨i, hi⟩
        obtain ⟨j, hj⟩ := hgbase i
        exact ⟨j, hj.trans (congrArg g hi)⟩))
      (by
        have hsub : {p ∈ S.marks | MarkedPoint.map g p ∉ S'.marks} ⊆
            {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks} \ {p₀} := by
          rintro p ⟨hp, hpg⟩
          refine ⟨⟨hp, fun hpf => hpg ?_⟩, fun h => hpg ?_⟩
          · have hne : MarkedPoint.map f p ≠ q₀ := fun h => by
              have : p = p₀ := S.injOn_pt hp hp₀
                (f.injective ((congrArg MarkedPoint.pt h).trans hpt₀))
              exact hne₀ (this ▸ hpf)
            obtain ⟨c, hc, -, hc1, hc'⟩ := hscale 1 _ hpf
            obtain rfl := hc1 hne
            rw [hgmap p hp _ hpf rfl rfl rfl rfl 1 one_pos (one_smul ℝ _).symm hc']
            exact hpf
          · obtain rfl : p = p₀ := h
            obtain ⟨c, hc, hc1, -, hc'⟩ := hscale 1 q₀ hq₀
            obtain rfl : c = a := (hc1 rfl).trans hα1
            rw [hgmap p hp q₀ hq₀ hpt₀ hpos₀ hcol₀ hdeg₀ c hc hvec₀ hc']
            exact hq₀
        have hfin : {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks}.Finite :=
          S.finite_marks.subset (sep_subset _ _)
        have h1 := ncard_le_ncard hsub (hfin.subset sdiff_subset)
        have hmem : p₀ ∈ {p ∈ S.marks | MarkedPoint.map f p ∉ S'.marks} := ⟨hp₀, hne₀⟩
        have h2 := ncard_sdiff_singleton_add_one hmem hfin
        omega)
    have hfg : g.trans (H 1) = f := Diffeomorph.ext hHg
    exact ⟨M, hfg ▸ hM.trans_isotopy H hHs hH0 hfix hray (Or.inl hHb)⟩

end Published.Links
