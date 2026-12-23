/-
Disjoint dual circles of two circles that die under a homomorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualBetween
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Good dual circles

Let two disjoint circles die under a homomorphism `θ` of the fundamental group of a surface. If the
loops off both circles have all the values of `θ`, then the circles have disjoint dual circles that
die as well: the end of the arc of a dual circle is pushed along a loop of the capped surface off
the other circles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsSquare.exists_duals`.
-/

noncomputable section

open Set Canon CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K K' : Cut F} {H : Type*} [Group H]

/-- Paths in the arc of a dual circle with the same ends are homotopic. -/
theorem Cut.Dual.homotopic_of_mem_arc (e : K.Dual) {x y : K.base} (p q : Path x y)
    (hp : ∀ t, p t ∈ e.arc) (hq : ∀ t, q t ∈ e.arc) : p.Homotopic q := by
  obtain ⟨f, hf, hfi, hfe⟩ := exists_range_eq_arc (c := K.cap) e.isTransverse e.crossing
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact homotopic_of_mem_range (hf.isClosedEmbedding hfi).isEmbedding p q (fun t => hfe ▸ hp t)
    fun t => hfe ▸ hq t

/-- The closed curve of `a` and of `a` followed by a loop, when the loop has the value of another
one. -/
theorem apply_tied_eq {X : Type*} [TopologicalSpace X] {x y z : X}
    (θ : FundamentalGroup X x →* H) (u : Path x y) {a a' : Path y z} {c : Path z x} {p : Path x x}
    (ν : Path x x) (ha : a'.Homotopic (a.trans ((c.trans p).trans c.symm)))
    (hp : θ (FundamentalGroup.fromPath (.mk p)) = θ (FundamentalGroup.fromPath (.mk
      ((c.symm.trans ((a.symm.trans u.symm).trans (ν.symm.trans (u.trans a)))).trans c)))) :
    θ (FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm))) =
      θ (FundamentalGroup.fromPath (.mk ν)) := by
  let s : FundamentalGroup X x := FundamentalGroup.fromPath (.mk ((u.trans a).trans c))
  have h1 : FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm)) =
      s⁻¹ * (FundamentalGroup.fromPath (.mk p))⁻¹ * s := by
    have key : arrow (((u.trans a).trans a'.symm).trans u.symm) = arrow ((u.trans a).trans c) ≫
        inv (arrow p) ≫ inv (arrow ((u.trans a).trans c)) := by
      simp only [arrow_trans, arrow_symm, arrow_eq ha]
      simp
    rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv] at key
    exact key
  have h2 : FundamentalGroup.fromPath (.mk ν) = s⁻¹ * (FundamentalGroup.fromPath (.mk ((c.symm.trans
      ((a.symm.trans u.symm).trans (ν.symm.trans (u.trans a)))).trans c)))⁻¹ * s := by
    have key : arrow ν = arrow ((u.trans a).trans c) ≫ inv (arrow
        ((c.symm.trans ((a.symm.trans u.symm).trans (ν.symm.trans (u.trans a)))).trans c)) ≫
          inv (arrow ((u.trans a).trans c)) := by
      simp
    rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv] at key
    exact key
  rw [h1, h2]
  simp only [map_mul, map_inv, hp]

/-- A dual circle of one of two circles that die can be changed, off the other one and off a dual
circle of that one, to a dual circle that dies. -/
theorem Cut.Dual.exists_bounds {L' : Cut K.base} {θ : FundamentalGroup F F.point →* H}
    (h1 : Body.Bounds θ.ker K.curve) (h2 : Body.Bounds θ.ker K'.curve)
    (hd : Disjoint K.curve.range K'.curve.range)
    (hL : K.cap.toFun '' K'.curve.range = L'.curve.range)
    (hθ : ∀ x, ∃ p : Path F.point F.point, (∀ t, p t ∉ K.curve.range ∪ K'.curve.range) ∧
      θ (FundamentalGroup.fromPath (.mk p)) = θ x)
    (e : K.Dual) (e' : K'.Dual) (he : Disjoint e.curve.range K'.curve.range)
    (he' : Disjoint e'.curve.range K.curve.range) (hee' : Disjoint e.curve.range e'.curve.range) :
    ∃ e₁ : K.Dual, Disjoint e₁.curve.range K'.curve.range ∧
      Disjoint e₁.curve.range e'.curve.range ∧ Body.Bounds θ.ker e₁.curve := by
  obtain ⟨d', hed'⟩ := e'.exists_isCarried he' hd.symm hL.symm
  obtain ⟨θ', hθ'⟩ := K.exists_lifts h1
  obtain ⟨θ'', hθ''⟩ := L'.exists_lifts ((hθ'.bounds_iff hd.symm hL).2 h2)
  let C : Set K.base := L'.curve.range ∪ d'.curve.range
  have hK' : K'.curve.range ⊆ K.curve.rangeᶜ := fun x hx hx' => disjoint_left.1 hd hx' hx
  have hC : K.cap.toFun '' (K'.curve.range ∪ e'.curve.range) = C :=
    (image_union ..).trans (congrArg₂ _ hL hed'.image_curve)
  -- the values on the loops off the second circle and its dual circle
  have hq₀ : ∀ p : Path F.point F.point, (∀ t, p t ∉ K.curve.range ∪ K'.curve.range) →
      ∃ q : Path K.base.point K.base.point, (∀ t, q t ∉ L'.curve.range) ∧
        θ' (FundamentalGroup.fromPath (.mk q)) = θ (FundamentalGroup.fromPath (.mk p)) :=
    fun p hp => by
    obtain ⟨q, hq⟩ := K.exists_image p fun t h => hp t (.inl h)
    refine ⟨q, fun t ht => ?_, (hθ'.apply_eq p q (fun t h => hp t (.inl h)) hq).symm⟩
    obtain ⟨x, hx, hxt⟩ := (Set.ext_iff.1 hL (q t)).2 ht
    exact hp t (.inr (K.cap.leftInvOn.injOn (hK' hx) (fun h => hp t (.inl h))
      (hxt.trans (hq t)) ▸ hx))
  have hval : ∀ z, ∃ p : Path K.base.point K.base.point, (∀ t, p t ∉ C) ∧
      θ' (FundamentalGroup.fromPath (.mk p)) = θ' z := fun z => by
    obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) z
    obtain ⟨p₀, hp₀, h₀⟩ := hθ (FundamentalGroup.fromPath (.mk p))
    obtain ⟨q₀, hq₀', h₀'⟩ := hq₀ p₀ hp₀
    obtain ⟨r₀, hr₀⟩ := L'.exists_image q₀ hq₀'
    obtain ⟨p₁, q₁, hp₁, hq₁, -, h₁⟩ := L'.exists_loop_off d' finite_empty (notMem_empty _)
      (FundamentalGroup.fromPath (.mk r₀))
    refine ⟨p₁, hp₁, ?_⟩
    rw [hθ''.apply_eq p₁ q₁ (fun t h => hp₁ t (.inl h)) hq₁, h₁, ← hθ''.apply_eq q₀ r₀ hq₀' hr₀,
      h₀', h₀, hθ'.apply_eq p q (fun t h => hp t (.inl h)) hq]
  -- a path from the end of the arc to the basepoint
  have hCc : IsClosed C := L'.curve.isCompact_range.isClosed.union d'.curve.isCompact_range.isClosed
  have hconn : IsPreconnected Cᶜ := by
    have h := isPreconnected_diff_diff_of_meetsOnce K.base.surface.orientation isOpen_univ
      (subset_univ _) (subset_univ _) d'.isTransverse (ncard_eq_one.2 d'.crossing)
      (by rw [← compl_eq_univ_sdiff]; exact L'.isConnected.isPreconnected)
    rwa [← compl_eq_univ_sdiff, Set.sdiff_eq, ← compl_union] at h
  have hw : K.base.point ∉ C := fun h => h.elim L'.notMem d'.notMem
  have h2C : K.cap.disc₂ 0 ∉ C := fun h => by
    obtain ⟨x, hx, hx2⟩ := (Set.ext_iff.1 hC _).2 h
    exact K.cap.mapsTo_toFun (hx.elim (fun h => hK' h) fun h h' => disjoint_left.1 he' h h')
      (hx2 ▸ .inr rfl)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.base
  have hj : JoinedIn Cᶜ (K.cap.disc₂ 0) K.base.point :=
    (hCc.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨_, hw⟩, hconn⟩).joinedIn _ h2C _ hw
  let c : Path (K.cap.disc₂ 0) (K.cap.toFun F.point) := hj.somePath
  have hc : ∀ t, c t ∈ Cᶜ := hj.somePath_mem
  -- the push
  obtain ⟨x, u, a, ha, hx, hall⟩ := e.exists_tied
  obtain ⟨p₀, hp₀, h₀⟩ := hθ x
  obtain ⟨ν, -, hν⟩ := hq₀ p₀ hp₀
  obtain ⟨p₁, hp₁, h₁⟩ := hval (FundamentalGroup.fromPath (.mk
    ((c.symm.trans ((a.symm.trans u.symm).trans (ν.symm.trans (u.trans a)))).trans c)))
  have hq : ∀ t, ((c.trans p₁).trans c.symm) t ∉ C :=
    trans_mem (S := Cᶜ) (trans_mem hc hp₁) fun t => hc _
  obtain ⟨g, e₁, a', he₁, hg, ha', haq⟩ := e.exists_image_trans hCc a ha _ hq
  have hdis : ∀ {S : Set F}, S ⊆ K'.curve.range ∪ e'.curve.range → Disjoint e.curve.range S →
      Disjoint e₁.curve.range S := fun {S} hS hd => by
    rw [← he₁]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hyS
    have h := hg _ (.inr ((Set.ext_iff.1 hC _).1 ⟨_, hS hyS, rfl⟩))
    exact disjoint_left.1 hd hy (g.toDiffeomorph.injective h ▸ hyS)
  refine ⟨e₁, hdis subset_union_left he, hdis subset_union_right hee', ?_⟩
  obtain ⟨x', a₁, p, q, ha₁, hx', hp, hq, hxp, hqa⟩ := hall e₁
  rw [hx' _ inferInstance, MonoidHom.mem_ker]
  have h2 : θ (x'⁻¹ * x) = θ x := by
    rw [hxp, hθ'.apply_eq p q hp hq, Path.Homotopic.Quotient.eq.2 hqa]
    exact (apply_tied_eq (X := K.base) θ' u ν
      ((e₁.homotopic_of_mem_arc a₁ a' ha₁ ha').trans haq) h₁).trans (hν.trans h₀)
  rwa [map_mul, map_inv, mul_eq_right, inv_eq_one] at h2

/-- Two circles that are cut one after the other do not separate the surface. -/
theorem Cut.IsSquare.isConnected {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base}
    (hK : K.IsSquare K' L' L h) : IsConnected (K.curve.range ∪ K'.curve.range)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hL : IsOpen L'.curve.rangeᶜ := L'.curve.isCompact_range.isClosed.isOpen_compl
  have h := isPreconnected_diff_singleton hrank (hL.sdiff isClosed_singleton)
    (isPreconnected_diff_singleton hrank hL L'.isConnected.isPreconnected (K.cap.disc₁ 0))
    (K.cap.disc₂ 0)
  have hK' : ∀ x ∈ K'.curve.range, x ∉ K.curve.range := fun x hx hx' =>
    disjoint_left.1 hK.disjoint hx' hx
  have key : K.cap.invFun '' ((L'.curve.rangeᶜ \ {K.cap.disc₁ 0}) \ {K.cap.disc₂ 0}) =
      (K.curve.range ∪ K'.curve.range)ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, ⟨⟨hy, h1⟩, h2⟩, rfl⟩
      have hyc : y ∉ K.cap.centres := fun h => h.elim h1 h2
      refine fun h => h.elim (K.cap.mapsTo_invFun hyc) fun h => hy ?_
      exact (Set.ext_iff.1 hK.image_curve' y).1 ⟨_, h, K.cap.rightInvOn hyc⟩
    · have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
      have hxc := K.cap.mapsTo_toFun hxK
      refine ⟨K.cap.toFun x, ⟨⟨fun h => ?_, fun h => hxc (.inl h)⟩, fun h => hxc (.inr h)⟩,
        K.cap.leftInvOn hxK⟩
      obtain ⟨z, hz, hzx⟩ := (Set.ext_iff.1 hK.image_curve' _).2 h
      exact hx (.inr (K.cap.leftInvOn.injOn (hK' z hz) hxK hzx ▸ hz))
  exact ⟨⟨F.point, fun h => h.elim K.notMem K'.notMem⟩, key ▸ h.image _ fun y hy =>
    (SimpleClosedCurve.CutAndCap.contMDiffAt_invFun
      fun h => h.elim hy.1.2 hy.2).continuousAt.continuousWithinAt⟩

/-- **Good disjoint dual circles.** Two circles that die and are cut in both orders have disjoint
dual circles that die. -/
theorem Cut.IsSquare.exists_duals {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base}
    (hK : K.IsSquare K' L' L h) {θ : FundamentalGroup F F.point →* H}
    (h1 : Body.Bounds θ.ker K.curve) (h2 : Body.Bounds θ.ker K'.curve)
    (hθ : ∀ x, ∃ p : Path F.point F.point, (∀ t, p t ∉ K.curve.range ∪ K'.curve.range) ∧
      θ (FundamentalGroup.fromPath (.mk p)) = θ x) :
    ∃ (e : K.Dual) (e' : K'.Dual) (d : L.Dual) (d' : L'.Dual), e.IsCarried d ∧ e'.IsCarried d' ∧
      Disjoint e.curve.range e'.curve.range ∧ Body.Bounds θ.ker e.curve ∧
        Body.Bounds θ.ker e'.curve := by
  obtain ⟨e₀, e₀', h₀, h₀', h₀₀⟩ := Cut.exists_duals hK.disjoint hK.isConnected
  obtain ⟨e, he, hee', hb⟩ := e₀.exists_bounds h1 h2 hK.disjoint hK.image_curve' hθ e₀' h₀ h₀' h₀₀
  obtain ⟨e', he', hee, hb'⟩ := e₀'.exists_bounds h2 h1 hK.disjoint.symm hK.image_curve
    (fun x => (hθ x).imp fun p hp => ⟨union_comm K.curve.range _ ▸ hp.1, hp.2⟩) e h₀' he hee'.symm
  obtain ⟨d, hd⟩ := e.exists_isCarried he hK.disjoint hK.image_curve.symm
  obtain ⟨d', hd'⟩ := e'.exists_isCarried he' hK.disjoint.symm hK.image_curve'.symm
  exact ⟨e, e', d, d', hd, hd', hee.symm, hb, hb'⟩

end FurtherProofs.FloerNaturality

end
