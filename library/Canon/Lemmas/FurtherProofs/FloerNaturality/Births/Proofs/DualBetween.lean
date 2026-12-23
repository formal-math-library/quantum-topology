/-
Dual circles between two given ones, and the closed curve of two dual circles that bound discs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PathPushes

/-!
# Dual circles between two given ones

Every class of paths from one new point of the capped surface to the other holds the arc of a dual
circle: push the second new point along a loop. So if the closed curve of two dual circles dies in
the union of two handlebodies, a third dual circle is near one of them for the first handlebody and
near the other for the second.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_near_near`: the dual circle in between.
-/

noncomputable section

open Set Filter Topology Canon CategoryTheory
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The path `a` followed by a loop `a⁻¹ u⁻¹ n⁻¹ u a` closes up with `a` to the loop `n`. -/
theorem mk_trans_symm_eq {X : Type*} [TopologicalSpace X] {x y z : X} (u : Path x y)
    (a a' : Path y z) (n : Path x x)
    (h : a'.Homotopic (a.trans ((a.symm.trans u.symm).trans (n.symm.trans (u.trans a))))) :
    Path.Homotopic.Quotient.mk (((u.trans a).trans a'.symm).trans u.symm) = .mk n := by
  let u' : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩ := Path.Homotopic.Quotient.mk u
  let a₁ : (⟨y⟩ : FundamentalGroupoid X) ⟶ ⟨z⟩ := Path.Homotopic.Quotient.mk a
  let n' : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨x⟩ := Path.Homotopic.Quotient.mk n
  have key : ((u' ≫ a₁) ≫ inv (a₁ ≫ (inv a₁ ≫ inv u') ≫ inv n' ≫ u' ≫ a₁)) ≫ inv u' = n' := by
    simp
  simp only [← Groupoid.inv_eq_inv] at key
  have hq := Path.Homotopic.Quotient.eq.2 h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hq ⊢
  rw [hq]
  exact key

/-- **The second end of the arc is pushed along a loop** off a closed set by a diffeomorphism that
is the identity on the circle of the cut and on the closed set. -/
theorem Cut.Dual.exists_image_trans (e : K.Dual) {C : Set K.base} (hC : IsClosed C)
    (a : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)) (ha : ∀ t, a t ∈ e.arc)
    (q : Path (K.cap.disc₂ 0) (K.cap.disc₂ 0)) (hq : ∀ t, q t ∉ C) :
    ∃ (g : Diffeo F F) (e' : K.Dual) (a' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)),
      g '' e.curve.range = e'.curve.range ∧
        (∀ x, x ∈ K.curve.range ∨ K.cap.toFun x ∈ C → g x = x) ∧ (∀ t, a' t ∈ e'.arc) ∧
          a'.Homotopic (a.trans q) := by
  have h12 : K.cap.disc₂ 0 ≠ K.cap.disc₁ 0 := fun h =>
    disjoint_left.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, h⟩
  have hp : K.base.point ∉ K.cap.centres := K.cap.mapsTo_toFun K.notMem
  let P : Set K.cap.surface.carrier := {K.cap.disc₁ 0, K.cap.toFun F.point}
  have h0 : K.cap.disc₂ 0 ∉ P := by
    rintro (h | h)
    exacts [h12 h, hp (.inr h.symm)]
  obtain ⟨Φ, hΦ, hnear⟩ := exists_drags_loop K.cap.surface.orientation (P := P) hC
    ((finite_singleton _).insert _) K.cap.isLocalDiffeomorph_disc₂ h0 q hq
  have ho : IsOrientationPreserving K.cap.surface.orientation K.cap.surface.orientation Φ :=
    hΦ.1.isCompactlyIsotopicToId.isOrientationPreserving
  have hΦp : Φ (K.cap.toFun F.point) = K.cap.toFun F.point :=
    (hΦ.eventually_eq (.inr (.inr rfl))).self_of_nhds
  let h : Diffeo K.base K.base := ⟨Φ, ho, hΦp⟩
  have hh : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y := by
    rintro z (rfl | rfl)
    exacts [hΦ.eventually_eq (.inr (.inl rfl)), hnear]
  obtain ⟨g, hK, hg⟩ := K.exists_induces_of_eventually_eq h hh
  have hgK : ∀ x ∈ K.curve.range, g x = x := fun x hx => (hg x hx).self_of_nhds
  obtain ⟨e', he'⟩ := e.exists_image hgK
  have harc := image_arc hK (fun z hz => (hh z hz).self_of_nhds) he'
  let a' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0) := (a.map Φ.continuous).cast
    (hΦ.eventually_eq (z := K.cap.disc₁ 0) (.inr (.inl rfl))).self_of_nhds.symm hΦ.2.1.symm
  refine ⟨g, e', a', he', fun x hx => ?_, fun t => harc ▸ mem_image_of_mem h (ha t),
    hΦ.2.2 _ (.inr (.inl rfl)) a a' fun _ => rfl⟩
  by_cases hxK : x ∈ K.curve.range
  · exact hgK x hxK
  have hgx : g x ∉ K.curve.range := fun h =>
    hxK (g.toDiffeomorph.injective (hgK _ h) ▸ h)
  exact K.cap.leftInvOn.injOn hgx hxK ((hK.apply_toFun x hxK).symm.trans
    (hΦ.eventually_eq (.inl (hx.resolve_left hxK))).self_of_nhds)

/-- Every class of loops is that of the arcs of a given dual circle and another one. -/
theorem Cut.Dual.exists_arc (e : K.Dual) (u : Path K.base.point (K.cap.disc₁ 0))
    (a : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)) (ha : ∀ t, a t ∈ e.arc)
    (n : FundamentalGroup K.base K.base.point) :
    ∃ (e' : K.Dual) (a' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)), (∀ t, a' t ∈ e'.arc) ∧
      FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm)) = n := by
  obtain ⟨ν, hν⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath n)
  obtain ⟨-, e', a', -, -, ha', haa'⟩ := e.exists_image_trans isClosed_empty a ha
    ((a.symm.trans u.symm).trans (ν.symm.trans (u.trans a))) fun t => notMem_empty _
  exact ⟨e', a', ha', (mk_trans_symm_eq (X := K.cap.surface.carrier) u a a' ν haa').trans hν⟩

/-- Two loops made of three paths between two points form the third one. -/
theorem fromPath_trans_symm_mul {X : Type*} [TopologicalSpace X] {x y z : X} (u : Path x y)
    (a a' a'' : Path y z) :
    FundamentalGroup.fromPath (.mk (((u.trans a').trans a''.symm).trans u.symm)) *
        FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm)) =
      FundamentalGroup.fromPath (.mk (((u.trans a).trans a''.symm).trans u.symm)) := by
  let u' : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩ := Path.Homotopic.Quotient.mk u
  let b : Path y z → ((⟨y⟩ : FundamentalGroupoid X) ⟶ ⟨z⟩) := Path.Homotopic.Quotient.mk
  have key : (((u' ≫ b a) ≫ inv (b a')) ≫ inv u') ≫ ((u' ≫ b a') ≫ inv (b a'')) ≫ inv u' =
      ((u' ≫ b a) ≫ inv (b a'')) ≫ inv u' := by
    simp
  simp only [← Groupoid.inv_eq_inv] at key
  exact key

/-- **A dual circle in between.** If the closed curve of two dual circles dies in the union of two
handlebodies, then a third dual circle is near one of them for the first handlebody and near the
other for the second. -/
theorem Cut.Dual.exists_near_near {X Y : Body K.base} (hX : X.Normal) {e e'' : K.Dual}
    (h : e.Near (X ⊔ Y) e'') : ∃ e' : K.Dual, e.Near X e' ∧ e'.Near Y e'' := by
  obtain ⟨u, a, a'', ha, ha'', h⟩ := h
  rw [sup_comm, Subgroup.mem_sup_of_normal_right] at h
  obtain ⟨n, hn, m, hm, hmn⟩ := h
  obtain ⟨e', a', ha', hm'⟩ := e.exists_arc u a ha m
  refine ⟨e', ⟨u, a, a', ha, ha', hm'.symm ▸ hm⟩, u, a', a'', ha', ha'', ?_⟩
  have hmul := fromPath_trans_symm_mul (X := K.cap.surface.carrier) u a a' a''
  have hn' := mul_right_cancel ((congrArg (_ * ·) hm').symm.trans (hmul.trans hmn.symm))
  exact hn'.symm ▸ hn

end FurtherProofs.FloerNaturality

end
