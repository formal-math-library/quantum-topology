import Canon.Lemmas.GroupTheory.Crossing.PointPush
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Pair.PushLift
import Canon.Surface.Wajnryb.Proofs.Push.SwapPair
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Pair.PairClass

/-!
# The stabiliser of a pair of curves

A word of the group of the first curve that fixes the third fixes, one genus lower, the class of
the rim of the first hole, so up to a word of the pair it is a push times a push turned round.
Counting the crossings with the loop round the pushed point shows that both pushes run in the
vertex group of that rim, where they are words of the pair.  Hence the swap of the two curves
carries the word back into the group of the first curve.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.mem_pairGroup_of_fixes`
* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.swapWord_conj_mem_of_fixes`
-/

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

open CrossingMap (IsCrossed Covers shift)

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {h : ℕ}

/-- An automorphism of the cut surface that is inner on the closed one does not turn the rim of
the next hole round. -/
theorem isConj_of_covers (hh : 1 ≤ h) {θ : MulAut (CutGroup h)} {d : SurfaceGroup h}
    (hθ : Covers (collapseHom h) θ d)
    (hb : IsConj (cutTail h ((puncturedTuple h).x 0)) (θ (cutTail h ((puncturedTuple h).x 0))) ∨
      IsConj (cutTail h ((puncturedTuple h).x 0))⁻¹ (θ (cutTail h ((puncturedTuple h).x 0)))) :
    IsConj (cutTail h ((puncturedTuple h).x 0)) (θ (cutTail h ((puncturedTuple h).x 0))) := by
  refine hb.resolve_right fun hc => ?_
  have e := (collapseHom h).map_isConj hc
  rw [map_inv, hθ, collapseHom_cutTail, (closeHom_tuple hh).1] at e
  obtain ⟨c, hc'⟩ := isConj_iff.1 e
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  refine not_isConj_rim_inv (h := h') (c⁻¹ * d) ?_
  rw [← mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at hc'
  calc c⁻¹ * d * (universalTuple (h' + 1)).x 0 * (c⁻¹ * d)⁻¹
      = c⁻¹ * (d * (universalTuple (h' + 1)).x 0 * d⁻¹) * c := by group
    _ = _ := by rw [mul_assoc c⁻¹, ← hc']; group

namespace TwistMarking

variable {G : Type} [Group G] {M : Type*} [Group M] {C : Type*} [MulAction M C]
  {x : ℕ → G} {φ : G →* M} (Mk : TwistMarking (h + 1) x φ) {c : C}

/-- The turn along the tail has a lift that is trivial on the closed surface and takes the rim to
a conjugate of the inverse of the partner. -/
theorem exists_turnTail_lift (hh : 2 ≤ h) : ∃ (t : CutTriple h) (d : PuncturedGroup h),
    (turnTail (h + 1) x, t) ∈ Mk.lifts ∧ Covers (collapseHom h) t.2.1 1 ∧
      fillHom h (t.2.1 (rimLoop h)) = d * (puncturedRelator h)⁻¹ * d⁻¹ := by
  let S : Subgroup (G × CutTriple h) :=
    { carrier := {p | p ∈ Mk.lifts ∧ p.2.2.1 (rimLoop h) = rimLoop h ∧
        p.2.2.1 (partnerLoop h) = partnerLoop h}
      one_mem' := ⟨one_mem _, rfl, rfl⟩
      mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1,
        show p.2.2.1 (q.2.2.1 _) = _ by rw [hq.2.1, hp.2.1],
        show p.2.2.1 (q.2.2.1 _) = _ by rw [hq.2.2, hp.2.2]⟩
      inv_mem' := fun {p} hp => ⟨inv_mem hp.1,
        show p.2.2.1.symm _ = _ by rw [MulEquiv.symm_apply_eq, hp.2.1],
        show p.2.2.1.symm _ = _ by rw [MulEquiv.symm_apply_eq, hp.2.2]⟩ }
  obtain ⟨⟨_, τ⟩, ⟨hτ, hτr, hτp⟩, rfl : _ = tailWord (h + 1) x⟩ :
      tailWord (h + 1) x ∈ S.map (MonoidHom.fst G _) :=
    _root_.list_prod_mem fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [show x (j + 2) = cutFamily x j from (cutFamily_of_pos (by omega)).symm]
      exact ⟨_, ⟨(Mk.shiftTriple_mem_lifts hh (show j ≤ 2 * h by omega)).1,
        Circle.cutAut_rimLoop (configCircle_valid hh (show j ≤ 2 * h by omega)) 1,
        Circle.cutAut_partnerLoop (configCircle_valid hh (show j ≤ 2 * h by omega))
          (configCircle_ne_lower j) 1⟩, rfl⟩
  obtain ⟨t, ht, ht2, hta⟩ := Mk.exists_flip_lift (by omega)
  refine ⟨τ * t * τ⁻¹, fillHom h (τ.2.1 (cutTail h ((puncturedTuple h).s 0))⁻¹),
    mul_mem (mul_mem hτ ht) (inv_mem hτ), fun z => ?_, ?_⟩
  · have h2 := (mul_mem (mul_mem hτ.1.1 ht.1.1) (inv_mem hτ.1.1)).2 z
    simp only [Prod.snd_mul, Prod.snd_inv, ht2, mul_one, mul_inv_cancel] at h2
    simpa using h2.symm
  · show fillHom h (τ.2.1 (t.2.1 (τ.2.1.symm (rimLoop h)))) = _
    have hτp' : τ.2.1 (partnerLoop h) = partnerLoop h := hτp
    rw [show τ.2.1.symm (rimLoop h) = rimLoop h from (MulEquiv.symm_apply_eq _).2 hτr.symm, hta]
    simp only [map_mul, map_inv, hτp', fillHom_partnerLoop, inv_inv]

variable (hloop : ∀ γ : Mk.Γ, Mk.Ψ γ • φ (swapWord x) • c = φ (swapWord x) • c →
    IsConj ((universalTuple (h + 1)).x 1)
        ((γ : MulAut (SurfaceGroup (h + 1))) ((universalTuple (h + 1)).x 1)) ∨
      IsConj ((universalTuple (h + 1)).x 1)⁻¹
        ((γ : MulAut (SurfaceGroup (h + 1))) ((universalTuple (h + 1)).x 1)))

include hloop

/-- Over a word fixing the third curve the rim of the next hole goes to itself or its inverse. -/
theorem isConj_cut_of_fixes (hh : 1 ≤ h) {u : G} {t : CutTriple h} (ht : (u, t) ∈ Mk.lifts)
    (hu : φ u • φ (swapWord x) • c = φ (swapWord x) • c) :
    IsConj (cutTail h ((puncturedTuple h).x 0)) (t.2.1 (cutTail h ((puncturedTuple h).x 0))) ∨
      IsConj (cutTail h ((puncturedTuple h).x 0))⁻¹
        (t.2.1 (cutTail h ((puncturedTuple h).x 0))) := by
  obtain ⟨hs, γ, d, e, f⟩ := ht
  set b := cutTail h ((puncturedTuple h).x 0)
  have hb : cutHom h b = (universalTuple (h + 1)).x 1 := (cutHom_cutTail_tuple hh).1
  have key : IsConj ((γ : MulAut (SurfaceGroup (h + 1))) (cutHom h b)) (cutHom h (t.2.1 b)) :=
    isConj_iff.2 ⟨d, by rw [← hs.1.1, f]; rfl⟩
  rw [← e] at hu
  rcases hloop γ hu with h1 | h1
  · rw [← hb] at h1
    exact .inl (isConj_of_isConj_cutHom hh (h1.trans key))
  · rw [← hb] at h1
    refine .inr ?_
    have h2 : IsConj (cutHom h b) (cutHom h (t.2.1 b)⁻¹) := by
      obtain ⟨k, hk⟩ := isConj_iff.1 (h1.trans key)
      exact isConj_iff.2 ⟨k, by rw [map_inv, ← hk]; group⟩
    obtain ⟨k, hk⟩ := isConj_iff.1 (isConj_of_isConj_cutHom hh h2)
    exact isConj_iff.2 ⟨k, by rw [← inv_inj, ← hk]; simp [b, mul_assoc]⟩

variable (hbase : ∀ u ∈ curveGroup (h + 1) x, φ u • c = c) (R : Relations (h + 1) x)

include hbase R

omit hloop in
/-- The words of the pair fix the third curve. -/
theorem fixes_of_mem_pairGroup {u : G} (hu : u ∈ pairGroup (h + 1) x) :
    φ u • φ (swapWord x) • c = φ (swapWord x) • c := by
  have e : u = swapWord x * ((swapWord x)⁻¹ * u * swapWord x) * (swapWord x)⁻¹ := by group
  rw [← mul_smul, ← map_mul, e, inv_mul_cancel_right, map_mul, mul_smul,
    hbase _ (R.swapWord_conj_mem hu)]

/-- Pushes with the lifts `L`, and turned ones, that fix the third curve are words of the pair, if
the pushes along the conjugates of the loop round the point are pushes turned round. -/
theorem push_mem_pairGroup (hh : 2 ≤ h)
    (hP : ∀ u ∈ keepGroup (h + 1) x, ∀ n ∈ pushGroup (h + 1) x,
      u * n * u⁻¹ ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    {c₀ : G} (hc₀ : c₀ ∈ pushGroup (h + 1) x)
    (hR : Commute (flipWord x) (c₀ * pushRelator x h * c₀⁻¹))
    {n m : G} (hn : n ∈ pushGroup (h + 1) x)
    (hm : m ∈ pushGroup (h + 1) x)
    (hfix : φ (n * (turnTail (h + 1) x * m * (turnTail (h + 1) x)⁻¹)) • φ (swapWord x) • c =
      φ (swapWord x) • c) :
    n * (turnTail (h + 1) x * m * (turnTail (h + 1) x)⁻¹) ∈ pairGroup (h + 1) x := by
  obtain ⟨L, hL, hLfst, hLt⟩ := Mk.exists_pushLift hh
  obtain ⟨β, hβ, hge, hle, hβR⟩ := exists_pushHom x h
  have hLβ : (MonoidHom.fst G (CutTriple h)).comp L = β := puncturedHom_ext (hLfst.trans hβ.symm)
  have hlift : ∀ v, (β v, (L v).2) ∈ Mk.lifts := fun v => by
    rw [← hLβ]; exact (hL v).1
  let Θ : PuncturedGroup h →* MulAut (CutGroup h) :=
    ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp ((MonoidHom.snd G (CutTriple h)).comp L)
  obtain ⟨de, hde, hv⟩ := CrossingMap.exists_crossed (fillHom h)
    fun o : Option (Fin h × Bool) => o.elim (Finsupp.single 1 1) fun _ => 0
  set P := puncturedTuple h
  set b := P.x 0
  set A := pairVertex h
  have hs0 : ∀ u, de (cutTail h u) = 0 := by
    have e : (fillHom h).comp (cutTail h) = MonoidHom.id _ :=
      MonoidHom.ext fun u => fillHom_cutTail u
    have h1 : IsCrossed (MonoidHom.id _) (de ∘ cutTail h) := e ▸ hde.comp (cutTail h)
    have h2 : IsCrossed (MonoidHom.id (PuncturedGroup h))
        (fun _ => (0 : PuncturedGroup h →₀ ℤ)) := fun _ _ => by simp [shift]
    have h3 := h1.eq_of_eqOn h2 (FreeGroup.closure_range_of _) (by
      rintro _ ⟨i, rfl⟩
      simp [cutTail, hv])
    exact congrFun h3
  have PP : CrossingMap.Push (fillHom h) (cutTail h) (rimLoop h) Θ de b :=
    { p_s := fillHom_cutTail
      p_r := fillHom_rimLoop
      gen := by
        rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨_ | i, rfl⟩
        · exact Subgroup.subset_closure (.inl rfl)
        · exact Subgroup.subset_closure (.inr ⟨FreeGroup.of i, by simp [cutTail]⟩)
      covers := fun w => (hL w).2.2
      fixes := fun w => (hL w).2.1
      crossed := hde
      de_r := hv none
      de_s := hs0 }
  have hβA : ∀ a ∈ A, β a ∈ pairGroup (h + 1) x := fun a ha =>
    map_pairVertex_le R β hβ (Subgroup.mem_map_of_mem β ha)
  have hcov : ∀ w, Covers (collapseHom h) (Θ w) (closeHom h w) := fun w z => by
    show closeHom h (fillHom h ((L w).2.2.1 z)) = _
    rw [(hL w).2.2 z]
    simp [collapseHom]
  have keep : ∀ {u : G} {t : CutTriple h} {d : SurfaceGroup h}, (u, t) ∈ Mk.lifts →
      Covers (collapseHom h) t.2.1 d → φ u • φ (swapWord x) • c = φ (swapWord x) • c →
      IsConj (cutTail h b) (t.2.1 (cutTail h b)) := fun ht hd hu =>
    isConj_of_covers (by omega) hd (Mk.isConj_cut_of_fixes hloop (by omega) ht hu)
  have hA : ∀ a ∈ A, IsConj (cutTail h b) (Θ a (cutTail h b)) := fun a ha =>
    keep (hlift a) (hcov a) (fixes_of_mem_pairGroup hbase R (hβA a ha))
  obtain ⟨tF, d, htF, hFcov, hFr⟩ := Mk.exists_turnTail_lift hh
  set F := turnTail (h + 1) x with hFdef
  have hF : F ∈ pairGroup (h + 1) x := tailWord_conj_flipWord_mem_pairGroup R.three_le
  obtain ⟨ξ, hξ, hξb, hξR⟩ := exists_separatingMap hh
  obtain ⟨χ, hχq, hχb, hχa⟩ := exists_arcCharacter hh
  set a := d * (P.y 0 * P.s 1)
  set a' := d * b
  have hV : shift (1 : SurfaceGroup h)⁻¹ (ξ (fillHom h (tF.2.1 (rimLoop h)))) +
      Finsupp.single (closeHom h a') 1 = Finsupp.single (closeHom h a) 1 := by
    rw [← eq_sub_iff_add_eq] at hξR
    rw [hFr, hξ.map_conj, hξ.map_inv, hξR]
    simp [a, a', closeHom_puncturedRelator, b, P]
    simp [shift, Finsupp.mapDomain_sub]
  obtain ⟨w₁, rfl⟩ := hge hn
  obtain ⟨w₂, rfl⟩ := hge hm
  -- the lifts
  have hT : IsConj (cutTail h b) ((Θ w₁ * (tF.2.1 * Θ w₂ * tF.2.1⁻¹)) (cutTail h b)) := by
    refine keep (t := (L w₁).2 * (tF * (L w₂).2 * tF⁻¹))
      (d := closeHom h w₁ * (1 * (closeHom h w₂ * 1⁻¹)))
      (mul_mem (hlift w₁) (mul_mem (mul_mem htF (hlift w₂)) (inv_mem htF))) ?_ hfix
    exact (hcov w₁).trans (hFcov.trans ((hcov w₂).trans hFcov.symm))
  have hw₂ := PP.mem_of_isConj_conj closure_pairVertex zero_mem_pairVertex
    crossLoop_conj_mem_pairVertex hA hLt (closeHom h) ker_closeHom_le
    (fun z hz => by
      rw [(closeHom_tuple (show 0 < h by omega)).1] at hz ⊢
      exact mem_zpowers_of_commute_rim hh (by omega) hz)
    hFcov (keep htF hFcov (fixes_of_mem_pairGroup hbase R hF)) hξ hξb hV χ hχq hχb
    (by
      simp only [a, a', map_mul] at hχa ⊢
      rw [show b = P.x 0 from rfl, hχb, hχa]
      simp) hT
  -- the second push runs in the vertex group, so the first does
  obtain ⟨v, hv', k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hw₂
  obtain ⟨w₀, rfl⟩ := hge hc₀
  set r := w₀ * puncturedRelator h * w₀⁻¹ with hr
  have hkr : k ∈ Subgroup.normalClosure {r} := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      (ker_closeHom_le_normalClosure hk)
    have := Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton r)) w₀⁻¹
    simpa [hr, mul_assoc] using this
  have hK : F * β k * F⁻¹ ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1) :=
    R.turnTail_conj_mem hP β hle (r := r) (by simpa [hr, hβR] using hR) hkr
  have hQ : F * β v * F⁻¹ ∈ pairGroup (h + 1) x := mul_mem (mul_mem hF (hβA v hv')) (inv_mem hF)
  have hQk : F * β v * F⁻¹ ∈ keepGroup (h + 1) x := by
    have hv'' : β v ∈ keepGroup (h + 1) x := pushGroup_le_keepGroup (hle ⟨v, rfl⟩)
    have := mul_mem (mul_mem R.turnTail_flipWord_mem.1 (R.flipWord_conj_mem hv'').1)
      (inv_mem R.turnTail_flipWord_mem.1)
    simpa [mul_assoc, ← hFdef] using this
  obtain ⟨_, hp, j, e⟩ := R.exists_eq_of_mem_sup (R.conj_mem_sup hP hQk hK)
  obtain ⟨w₃, rfl⟩ := hge hp
  have h1 : x 1 ^ j ∈ pairGroup (h + 1) x :=
    Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [pairSet])) j
  have eu : β w₁ * (F * β (v * k) * F⁻¹) = β (w₁ * w₃) * (x 1 ^ j * (F * β v * F⁻¹)) := by
    rw [map_mul, map_mul, mul_assoc (β w₁), ← mul_assoc (β w₃), ← e]
    group
  rw [eu] at hfix ⊢
  have hin : x 1 ^ j * (F * β v * F⁻¹) ∈ pairGroup (h + 1) x := mul_mem h1 hQ
  rw [map_mul, mul_smul, fixes_of_mem_pairGroup hbase R hin] at hfix
  exact mul_mem (hβA _ (PP.mem_of_isConj closure_pairVertex zero_mem_pairVertex
    crossLoop_conj_mem_pairVertex hA hLt (keep (hlift _) (hcov _) hfix))) hin

/-- **The stabiliser of the pair.** Let the configuration of genus `h` be complete and its
classes that fix the class of the first rim lie in the group of the stabiliser one genus lower.
Then a word of the group of the first curve that fixes the third is a word of the pair. -/
theorem mem_pairGroup_of_fixes
    (hP : ∀ u ∈ keepGroup (h + 1) x, ∀ n ∈ pushGroup (h + 1) x,
      u * n * u⁻¹ ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    {c₀ : G} (hc₀ : c₀ ∈ pushGroup (h + 1) x)
    (hR : Commute (flipWord x) (c₀ * pushRelator x h * c₀⁻¹))
    (hsq : h + 1 = 3 → hyperWord (h + 1) x ^ 2 = 1) (hlow : Surface.Wajnryb.IsComplete h
        (outerTwist h))
    (hsurj : ∀ f : MulAut (SurfaceGroup h),
      (QuotientGroup.mk f : SurfaceOuter h) ∈
          Subgroup.closure (outerTwist h '' Set.Iic (2 * h)) →
        (IsConj ((universalTuple h).x 0) (f ((universalTuple h).x 0)) ∨
          IsConj ((universalTuple h).x 0)⁻¹ (f ((universalTuple h).x 0))) →
        (QuotientGroup.mk f : SurfaceOuter h) ∈ cutPairGroup h (outerTwist h))
    {u : G} (hu : u ∈ curveGroup (h + 1) x)
    (hfix : φ u • φ (swapWord x) • c = φ (swapWord x) • c) : u ∈ pairGroup (h + 1) x := by
  have h3 := R.three_le
  have hh : 2 ≤ h := by omega
  obtain ⟨θ, -, hcut, h1, hf, hp, hread⟩ := Mk.exists_cutClass hh
  set F := turnTail (h + 1) x with hFdef
  have hF : F ∈ pairGroup (h + 1) x := tailWord_conj_flipWord_mem_pairGroup h3
  have ha : ∀ i ≤ 2 * h, θ (cutMember (h + 1) x i) = outerTwist h i := fun i hi => by
    rw [cutMember, dif_pos (show i ≤ 2 * (h + 1 - 1) by omega)]
    exact hcut i _ hi
  have hC := cutData_curveGroup R θ (h1 _) (hf _) (hp _)
  -- one genus lower
  obtain ⟨t, ht⟩ := Mk.exists_curve_lift hh hu
  have hclose : (QuotientGroup.mk t.2.2 : SurfaceOuter h) ∈ cutPairGroup h (outerTwist h) := by
    refine hsurj _ ?_ ?_
    · rw [← hread ⟨u, hu⟩ t ht]
      refine Subgroup.closure_mono ?_ (hC.map_mem_closure R ⟨u, hu⟩ hu)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, hi, (ha i hi).symm⟩
    · have e := ht.1.1.2 (cutTail h ((puncturedTuple h).x 0))
      rw [collapseHom_cutTail, (closeHom_tuple (show 0 < h by omega)).1] at e
      rw [e]
      rcases Mk.isConj_cut_of_fixes hloop (by omega) ht hfix with h' | h'
      · have := (collapseHom h).map_isConj h'
        rw [collapseHom_cutTail, (closeHom_tuple (show 0 < h by omega)).1] at this
        exact .inl this
      · have := (collapseHom h).map_isConj h'
        rw [map_inv, collapseHom_cutTail, (closeHom_tuple (show 0 < h by omega)).1] at this
        exact .inr this
  obtain ⟨p, hp', hpθ⟩ := cutPairGroup_le_map h3 θ ha hclose
  replace hp' : (p : G) ∈ pairGroup (h + 1) x := Subgroup.mem_subgroupOf.1 hp'
  -- in the kernel of the pushes
  suffices main : ∀ v : curveGroup (h + 1) x, (v : G) ∈ keepGroup (h + 1) x → θ v = 1 →
      φ v • φ (swapWord x) • c = φ (swapWord x) • c → (v : G) ∈ pairGroup (h + 1) x by
    have hFθ : θ ⟨F, turnTail_mem_curveGroup⟩ = 1 := by
      have e : (⟨F, turnTail_mem_curveGroup⟩ : curveGroup (h + 1) x) =
          ⟨_, keepGroup_le_curveGroup tailWord_mem_keepGroup⟩ * ⟨_, flipWord_mem_curveGroup⟩ *
            (⟨_, keepGroup_le_curveGroup tailWord_mem_keepGroup⟩)⁻¹ := rfl
      rw [e, map_mul, map_mul, hf, mul_one, map_inv, mul_inv_cancel]
    have hθu : θ (p⁻¹ * ⟨u, hu⟩) = 1 := by
      rw [map_mul, map_inv, hread ⟨u, hu⟩ t ht, ← hpθ, inv_mul_cancel]
    have hfix' : ∀ {z w : G}, φ w • φ (swapWord x) • c = φ (swapWord x) • c →
        z ∈ pairGroup (h + 1) x → φ (z * w) • φ (swapWord x) • c = φ (swapWord x) • c :=
      fun hw hz => by rw [map_mul, mul_smul, hw, fixes_of_mem_pairGroup hbase R hz]
    rcases R.mem_or_mul_mem_keepGroup (Relations.pushGroup_sup_le_keepGroup hD)
        (mul_mem (inv_mem p.2) hu) with hk | hk
    · have := main (p⁻¹ * ⟨u, hu⟩) hk hθu (hfix' hfix (inv_mem hp'))
      simpa using mul_mem hp' this
    · have hk' : (p : G)⁻¹ * u * F⁻¹ ∈ keepGroup (h + 1) x := by
        simpa [mul_assoc] using mul_mem hk (inv_mem R.turnTail_flipWord_mem.1)
      have := main (p⁻¹ * ⟨u, hu⟩ * (⟨F, turnTail_mem_curveGroup⟩)⁻¹) hk'
        (by rw [map_mul, hθu, map_inv, hFθ, one_mul, inv_one]) (by
          show φ ((p : G)⁻¹ * u * F⁻¹) • _ = _
          rw [map_mul, mul_smul, fixes_of_mem_pairGroup hbase R (inv_mem hF)]
          exact hfix' hfix (inv_mem hp'))
      simpa [mul_assoc] using mul_mem hp' (mul_mem this hF)
  intro v hk hθv hv
  have hN := R.mem_pushKernel_of_cut hP hD hsq
    (fun hm => Mk.map_mul_flipWord_ne_one hh (inv_mem hm) (by simp)) θ hlow ha
    (by
      rintro ⟨w, hw⟩ (rfl | rfl | rfl)
      exacts [h1 hw, hf hw, hp hw]) hk hθv
  obtain ⟨n, hn, m, hm, k, e⟩ := R.exists_turnTail_eq hP hN
  have hz : x 1 ^ k ∈ pairGroup (h + 1) x :=
    Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [pairSet])) k
  rw [e] at hv ⊢
  rw [map_mul, mul_smul, fixes_of_mem_pairGroup hbase R hz] at hv
  exact mul_mem (Mk.push_mem_pairGroup hloop hbase R hh hP hc₀ hR hn hm hv) hz

/-- **The swap at the pair.** Under the hypotheses of `mem_pairGroup_of_fixes` the swap carries a
word of the group of the first curve that fixes the third back into that group. -/
theorem swapWord_conj_mem_of_fixes
    (hP : ∀ u ∈ keepGroup (h + 1) x, ∀ n ∈ pushGroup (h + 1) x,
      u * n * u⁻¹ ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    {c₀ : G} (hc₀ : c₀ ∈ pushGroup (h + 1) x)
    (hR : Commute (flipWord x) (c₀ * pushRelator x h * c₀⁻¹))
    (hsq : h + 1 = 3 → hyperWord (h + 1) x ^ 2 = 1) (hlow : Surface.Wajnryb.IsComplete h
        (outerTwist h))
    (hsurj : ∀ f : MulAut (SurfaceGroup h),
      (QuotientGroup.mk f : SurfaceOuter h) ∈
          Subgroup.closure (outerTwist h '' Set.Iic (2 * h)) →
        (IsConj ((universalTuple h).x 0) (f ((universalTuple h).x 0)) ∨
          IsConj ((universalTuple h).x 0)⁻¹ (f ((universalTuple h).x 0))) →
        (QuotientGroup.mk f : SurfaceOuter h) ∈ cutPairGroup h (outerTwist h))
    {u : G} (hu : u ∈ curveGroup (h + 1) x)
    (hfix : φ u • φ (swapWord x) • c = φ (swapWord x) • c) :
    (swapWord x)⁻¹ * u * swapWord x ∈ curveGroup (h + 1) x :=
  R.swapWord_conj_mem (Mk.mem_pairGroup_of_fixes hloop hbase R hP hD hc₀ hR hsq hlow hsurj hu hfix)

end TwistMarking

end FurtherProofs.DInvariant.Surface.Wajnryb
