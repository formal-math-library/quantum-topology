/-
Births along disjoint dual circles that differ by a curve that dies agree.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BandMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HalfTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.VerticalDual

/-!
# The foot move

The arcs of two disjoint dual circles of a cut form a closed curve on the capped surface. When this
curve dies in the upper handlebody, one foot of the handle can be moved once round it, and the two
dual circles give the same birth. The arcs are brought to the halves of the core of a band, and a
second handle is put on the band. Half a turn of the band exchanges the two dual circles of either
handle, and it keeps a dual circle of the second handle that runs through the first one.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq_of_disjoint`.
-/

noncomputable section

open CategoryTheory Set Filter Topology Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The image of a piece of a band under a diffeomorphism that moves its line. -/
theorem image_band {S : BasedSurface} {B : ℝ × ℝ → S} {g : Diffeo S S} {x y s s' v : ℝ}
    (hg : ∀ x, g (B (x, s)) = B (x + v, s')) :
    g '' (B '' (Icc x y ×ˢ {s})) = B '' (Icc (x + v) (y + v) ×ˢ {s'}) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(u + v, s'), ⟨⟨by simpa using hu.1, by simpa using hu.2⟩, rfl⟩, (hg u).symm⟩
  · rintro _ ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩
    refine ⟨_, ⟨(u - v, s), ⟨⟨?_, ?_⟩, rfl⟩, rfl⟩, (hg _).trans (by rw [sub_add_cancel])⟩
    · exact le_sub_iff_add_le.2 hu.1
    · exact sub_le_iff_le_add.2 hu.2

variable {F : BasedSurface} {C : Type u} [Category.{v} C] {T : BendTheory C}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- **The two halves of the core of a band give the same birth.** -/
theorem BendTheory.CommutesUpTo.birth_eq_of_isRound (hT : T.CommutesUpTo ε) {L : Cut F}
    {a a' : L.Dual} {B : ℝ × ℝ → L.base} (h : a.IsRound a' B) {P : T.Pair L.base}
    (hP : a.Near (T.upper P) a') : T.birth L a P = T.birth L a' P := by
  obtain ⟨r₀, t, hr₀, ht, hr₀B, htB⟩ := exists_halfTurn_shift h.isAnnularBand h.notMem
  have htL : ∀ b, t (L.disc b 0) = B (if b then 0 else 1 / 2, -1) := fun b => by
    rw [h.disc_zero, htB _ _ (by simp)]
    simp
  -- the second handle
  obtain ⟨F₂, K, rfl, hK'⟩ := L.exists_copy t fun b => by
    rw [htL]
    rintro (h' | h')
    · exact h.notMem ⟨_, h'⟩
    · exact h.notMem_centres_of_ne (by simp) h'
  have hK : K.IsBelow L B := fun b => by
    filter_upwards [hK' b, h.eventually_disc b,
      Cut.eventually_abs_foot_lt b (abs_zero.trans_lt one_half_pos)] with v h2 h3 h4
    refine h2.trans (congrArg L.cap.invFun ?_)
    rw [h3]
    refine (htB _ _ h4.le).trans (congrArg B ?_)
    simp [Cut.foot, sub_eq_neg_add]
  have hdisj := hK.disjoint_centres h
  obtain ⟨K', ρ, hA⟩ := Cut.exists_isAlong_of_disjoint L hdisj
  obtain ⟨L', ρ', hA'⟩ := Cut.exists_isAlong hA.disjoint.symm (union_comm _ _ ▸ hA.isConnected)
  obtain ⟨k, hs⟩ := hA.exists_isSquare hA'
  obtain ⟨σ, hσ⟩ := hK.exists_induces_shift h hs hA' htB
  obtain ⟨r, s, hr, hsK⟩ := hK.exists_induces_halfTurn h hr₀B
  have hfeet : ∀ b, K.disc b 0 ∉ L.curve.range ∧ L.cap.toFun (K.disc b 0) = t (L.disc b 0) :=
    fun b => by
      have h1 := (hK.eventually_toFun_disc h b).self_of_nhds
      refine ⟨h1.1, h1.2.trans ((congrArg B ?_).trans (htL b).symm)⟩
      simp [Cut.foot]
  -- pieces of the band
  have hshift : ∀ x y, t '' (B '' (Icc x y ×ˢ {0})) = B '' (Icc x y ×ˢ {-1}) := fun x y => by
    have := image_band (S := L.base) (g := t) (B := B) (x := x) (y := y) (s := 0) (s' := -1)
      (v := 0) fun x => by rw [htB _ _ (by simp)]; simp
    simpa using this
  have hturn : ∀ x y s, |s| ≤ 2 → r₀ '' (B '' (Icc x y ×ˢ {s})) =
      B '' (Icc (x + 1 / 2) (y + 1 / 2) ×ˢ {s}) := fun x y s hs =>
    image_band (S := L.base) fun x => hr₀B x s hs
  have hper : ∀ x y s, B '' (Icc (x + 1) (y + 1) ×ˢ {s}) = B '' (Icc x y ×ˢ {s}) := by
    intro x y s
    have := image_band (S := L.base) (g := Diffeo.refl _) (B := B) (x := x) (y := y) (s := s)
      (s' := s) (v := 1) fun x => (h.isAnnularBand.periodic x s).symm
    rw [← this]
    exact image_id _
  have hne : ∀ {x y x' y' : ℝ} {z : L.base}, z ∈ B '' (Icc x y ×ˢ {0}) →
      z ∉ B '' (Icc x' y' ×ˢ {-1}) := by
    rintro x y x' y' _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
    have h1 := (h.isAnnularBand.injective_mod _ _ hqq).1
    rw [show q.2 = 0 from hq.2, show q'.2 = -1 from hq'.2] at h1
    norm_num at h1
  -- dual circles of the second handle along the band
  have key : ∀ {c : L.Dual} {d : L'.Dual} {x y : ℝ}, c.arc = B '' (Icc x y ×ˢ {0}) →
      σ '' c.curve.range = d.curve.range → ∃ m : K.Dual, m.IsCarried d ∧
        Disjoint m.arc L.curve.range ∧ L.cap.toFun '' m.arc = B '' (Icc x y ×ˢ {-1}) := by
    intro c d x y hc hcd
    obtain ⟨m, hm⟩ := Cut.Dual.exists_isCarried_of_disjoint (K := K) (K' := K') hA.disjoint
      hs.image_curve.symm d (by
        refine Set.disjoint_left.2 fun z hz hzd => ?_
        have hzL := hA'.centres_notMem hz
        rw [← K'.range_disc_zero] at hz
        obtain ⟨b, rfl⟩ := hz
        rw [← hcd] at hzd
        obtain ⟨w, hw, hwb⟩ := hzd
        have hwL : w ∉ L.curve.range := fun hw' => hzL (by
          rw [← hσ.image_curve, ← hwb]
          exact mem_image_of_mem σ hw')
        have h1 := (hs.symm.eventually_apply_disc hA (Set.disjoint_left.2 fun z hz =>
          hA'.centres_notMem hz) b).self_of_nhds
        have h2 := hσ.apply_toFun w hwL
        rw [hwb] at h2
        rw [← h2] at h1
        have h3 : t (L.cap.toFun w) = L.disc b 0 :=
          (k.toDiffeomorph.symm_apply_apply _).symm.trans h1
        have h4 : t (L.cap.toFun w) ∈ t '' c.arc :=
          mem_image_of_mem t ((c.toFun_mem_arc_iff hwL).2 hw)
        rw [h3, hc, hshift, h.disc_zero] at h4
        exact hne (x := 0) (y := 1) ⟨(if b then 0 else 1 / 2, 0), ⟨by cases b <;> norm_num, rfl⟩,
          rfl⟩ h4)
    refine ⟨m, hm, hm.disjoint_arc hs hdisj, ?_⟩
    rw [hm.image_arc hs hσ hcd fun b => (hfeet b).2, hc, hshift]
  obtain ⟨d, hd⟩ := hσ.exists_dual a
  obtain ⟨d', hd'⟩ := hσ.exists_dual a'
  obtain ⟨m, hm, hmL, hmB⟩ := key h.arc hd
  obtain ⟨m', hm', hmL', hmB'⟩ := key h.arc' hd'
  obtain ⟨n, hn, hnK⟩ := hK.exists_vertical_dual h
  obtain ⟨b, hb⟩ := Cut.Dual.exists_isCarried_of_disjoint (K := K') (K' := K) hA.disjoint.symm
    hs.image_curve'.symm a (by
      refine Set.disjoint_left.2 fun z hz hza => ?_
      rw [← K.range_disc_zero] at hz
      obtain ⟨b, rfl⟩ := hz
      have h1 := (a.toFun_mem_arc_iff (hfeet b).1).2 hza
      rw [h.arc] at h1
      refine hne (x' := 0) (y' := 1 / 2) h1 ?_
      rw [(hfeet b).2, ← hshift, ← h.arc]
      exact mem_image_of_mem t (.inl (L.range_disc_zero ▸ ⟨b, rfl⟩)))
  have hmb : ∀ {m : K.Dual} {x y : ℝ}, Disjoint m.arc L.curve.range →
      L.cap.toFun '' m.arc = B '' (Icc x y ×ˢ {-1}) →
        Disjoint m.curve.range b.curve.range := by
    intro m x y hmL hmB
    refine Set.disjoint_left.2 fun z hz hzb => ?_
    have hzK : z ∉ K.curve.range := fun h' => Set.disjoint_left.1 hb.disjoint hzb h'
    have h1 := (m.toFun_mem_arc_iff hzK).2 hz
    have h2 : K.cap.toFun z ∈ a.curve.range := by
      rw [← hb.image_curve]
      exact mem_image_of_mem _ hzb
    have h3 := (a.toFun_mem_arc_iff fun h' => Set.disjoint_left.1 hmL h1 h').2 h2
    rw [h.arc] at h3
    exact hne h3 (hmB ▸ mem_image_of_mem _ h1)
  -- half a turn
  have ha : r '' a.curve.range = a'.curve.range := hr.image_eq_of_arc (by
    rw [h.arc, h.arc', hturn _ _ _ (by simp)]
    norm_num)
  have ha' : r '' a'.curve.range = a.curve.range := hr.image_eq_of_arc (by
    rw [h.arc, h.arc', hturn _ _ _ (by simp), ← hper 0]
    norm_num)
  have hsm : s '' m.curve.range = m'.curve.range := hsK.image_eq_of_arc (by
    have h1 : Disjoint (r '' m.arc) L.curve.range := by
      rw [← hr.image_curve]
      exact (disjoint_image_iff r.toDiffeomorph.injective).2 hmL
    have h2 : L.cap.toFun '' (r '' m.arc) = r₀ '' (L.cap.toFun '' m.arc) :=
      (image_image _ _ _).trans ((image_congr fun z hz =>
        (hr.apply_toFun z fun h' => Set.disjoint_left.1 hmL hz h').symm).trans
          (image_image _ _ _).symm)
    have h3 : r₀ '' (B '' (Icc 0 (1 / 2) ×ˢ {-1})) = B '' (Icc (1 / 2) 1 ×ˢ {-1}) := by
      rw [hturn _ _ _ (by norm_num), zero_add, add_halves]
    exact (L.cap.leftInvOn.injOn.image_eq_image_iff
      (fun z hz h' => Set.disjoint_left.1 h1 hz h')
      fun z hz h' => Set.disjoint_left.1 hmL' hz h').1
        (h2.trans ((congrArg (r₀ '' ·) hmB).trans (h3.trans hmB'.symm))))
  have hsn : s '' n.curve.range = n.curve.range :=
    hsK.image_eq_of_arc (hn ▸ h.image_halfTurn_vertical hr₀B hr)
  exact hT.birth_eq_of_halfTurn hs hb hm hm' (hmb hmL hmB) (hmb hmL' hmB') ht hσ hd hd' hr₀ hr ha
    ha' hsK hsm hsn (T.bend_eq_of_near h.disjoint hP)
    (T.bend_eq_of_near (hK.disjoint_vertical h hmL hmB hn hnK)
      (hK.near_vertical h hmL hmB hn (T.normal_upper _) (T.adds_upper_bend L a P).bounds))

/-- **The foot move.** Two disjoint dual circles give the same birth when their arcs form a closed
curve that dies in the upper handlebody. -/
theorem BendTheory.CommutesUpTo.birth_eq_of_disjoint (hT : T.CommutesUpTo ε) {K : Cut F}
    {e e' : K.Dual} (hd : Disjoint e.curve.range e'.curve.range) {P : T.Pair K.base}
    (h : e.Near (T.upper P) e') : T.birth K e P = T.birth K e' P := by
  obtain ⟨d, d', B, he, he', hr⟩ := Cut.Dual.exists_isRound hd
  exact (he.birth_eq P).trans
    ((hT.birth_eq_of_isRound hr (h.of_isTurned he he')).trans (he'.birth_eq P).symm)

end FurtherProofs.FloerNaturality

end
