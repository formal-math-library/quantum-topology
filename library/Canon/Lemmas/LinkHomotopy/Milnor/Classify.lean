/-
Non-repeating Milnor invariants classify smooth string links up to link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.Depth
import Canon.Lemmas.LinkHomotopy.Milnor.Exists
import Canon.Lemmas.LinkHomotopy.Plane.InteriorArcs
import Canon.Lemmas.LinkHomotopy.KernelSurjective
import Canon.Lemmas.LinkHomotopy.Relation

/-!
# The classification by longitude words

If the longitude words of two configurations agree in the reduced free groups of the other
punctures, the configurations are link homotopic: by induction the sublinks are, so the stack of
one with the reflection of the other is that of a loop of the last strand, whose value is trivial,
and a loop with trivial value in the reduced free group has trivial class.  Milnor's invariants
are the coefficients of these words.

## Main results

* `LinkHomotopy.loopConfigClass_eq_one_of_value`, `LinkHomotopy.homotopic_of_longitudeWords`.
* `LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic`,
  `LinkHomotopy.linkHomotopic_of_milnorInvariant_eq`.
* `LinkHomotopy.exists_word_of_isMilnorInvariant`.
-/

open Set Filter Metric
open scoped Topology unitInterval
open DiscStringLink (cylinder puncturedDisc IsArcSystem IsMeridianHom openDisc centres complement
  IsSmoothStringLink IsMilnorInvariant LinkHomotopic)

noncomputable section

namespace LinkHomotopy

/-- Deleting two letters in either order gives the same word. -/
theorem deleteWord_deleteWord {m : ℕ} (i : Fin (m + 1)) (w : FreeGroup (Fin (m + 2))) :
    ReducedFreeGroup.deleteWord i (ReducedFreeGroup.deleteWord (Fin.last (m + 1)) w) =
      ReducedFreeGroup.deleteWord (Fin.last m) (ReducedFreeGroup.deleteWord i.castSucc w) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((ReducedFreeGroup.deleteWord i).comp (ReducedFreeGroup.deleteWord (Fin.last (m + 1))))
    ((ReducedFreeGroup.deleteWord (Fin.last m)).comp (ReducedFreeGroup.deleteWord i.castSucc))
    fun x => ?_) w
  simp only [MonoidHom.comp_apply]
  induction x using Fin.lastCases with
  | last =>
    conv_lhs => rw [ReducedFreeGroup.deleteWord_self, map_one]
    have e : Fin.last (m + 1) = i.castSucc.succAbove (Fin.last m) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_last]), Fin.succ_last]
    rw [e, ReducedFreeGroup.deleteWord_succAbove, ReducedFreeGroup.deleteWord_self]
  | cast y =>
    conv_lhs => rw [show y.castSucc = (Fin.last (m + 1)).succAbove y by simp,
      ReducedFreeGroup.deleteWord_succAbove]
    induction y using Fin.succAboveCases i with
    | x => simp
    | p z =>
      rw [← Fin.castSucc_succAbove_castSucc, ReducedFreeGroup.deleteWord_succAbove,
        ReducedFreeGroup.deleteWord_succAbove,
        show z.castSucc = (Fin.last m).succAbove z by simp, ReducedFreeGroup.deleteWord_succAbove]

/-- **A loop of the last point with trivial value has trivial class.** -/
theorem loopConfigClass_eq_one_of_value {m : ℕ} {p : Fin (m + 1) ↪ openDisc} {l : List (Fin m)}
    (hl : l.Pairwise fun i j => (centres p i.castSucc).re ≤ (centres p j.castSucc).re)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    (η : Path (centres p (Fin.last m)) (centres p (Fin.last m)))
    (hη : ∀ t, η t ∈ otherFree p (Fin.last m))
    (hval : pathValue (planeValue (fun i : Fin m => centres p i.castSucc) l
      fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)) _ _ η = 1) :
    loopConfigClass (Fin.last m) η hη = 1 := by
  have hq : ∀ i : Fin m, centres p i.castSucc ≠ centres p (Fin.last m) := fun i =>
    (centres_injective p).ne (Fin.castSucc_lt_last i).ne
  let b : puncturedDisc fun i : Fin m => centres p i.castSucc :=
    ⟨centres p (Fin.last m), Metric.ball_subset_closedBall (centres_mem_ball p _),
      fun hmem => hmem.elim fun (i : Fin m) hi => hq i hi⟩
  obtain ⟨a, ha⟩ := Plane.exists_isArcSystem
    (p := fun i : Fin m => centres p i.castSucc) (b := (b : ℂ))
    ((centres_injective p).comp (Fin.castSucc_injective m))
    (fun i => mem_ball_zero_iff.1 (centres_mem_ball p _))
    (mem_ball_zero_iff.1 (centres_mem_ball p _)) hq
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  obtain ⟨Θ, -, -, hrep⟩ := exists_kernelHom (p := p) (b := b) rfl
  have hη' : ∀ t, η t ∈ puncturedDisc fun i : Fin m => centres p i.castSucc := fun t => by
    rw [← otherFree_last]; exact hη t
  obtain ⟨v, hv⟩ := (Plane.bijective_of_isMeridianHom ha he).2 (Plane.loopClass η hη')
  obtain ⟨Φ, hΦ, hdetect⟩ := exists_planeHom (b := b) hl hnd hall
  have hv1 : ReducedFreeGroup.mk _ v = 1 := (hdetect a e ha he v).1 (by
    rw [hv, Plane.loopClass, VanKampen.loopClass, hΦ]
    exact (VanKampen.congr_of_forall_eq (pathValue _) _ _ fun t => rfl).trans hval)
  have h := configClassHom_kernelHom (p := p) (b := b) rfl hrep hη'
  rw [← hv, kernelHom_eq_of_mk_eq rfl ha he hrep (w' := 1) (hv1.trans (map_one _).symm), map_one,
    map_one, map_one] at h
  exact (h.trans rfl).symm

/-- The words of the longitudes of `c` and `c'` agree in the reduced free groups of the other
punctures. -/
def HaveEqualWords {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p} {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem p b a) (e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ)
    (c c' : Config p) : Prop :=
  ∀ j : Fin n, ∃ (w w' : FreeGroup (Fin n)) (δ δ' : Path (b : ℂ) b)
    (hδ : ∀ t, δ t ∈ puncturedDisc p) (hδ' : ∀ t, δ' t ∈ puncturedDisc p),
    e w = Plane.loopClass δ hδ ∧ e w' = Plane.loopClass δ' hδ' ∧
    c.IsLongitudeWord j (Plane.arcPath ha j) δ (n - 1) ∧
    c'.IsLongitudeWord j (Plane.arcPath ha j) δ' (n - 1) ∧
    ∀ v : List (Fin n), v.Nodup → j ∉ v →
      FreeGroup.magnusSubwordCoeff v w = FreeGroup.magnusSubwordCoeff v w'

/-- **Configurations with equal longitude words are link homotopic.** -/
theorem homotopic_of_longitudeWords : ∀ {n : ℕ} {p : Fin n ↪ openDisc}
    {b : puncturedDisc (centres p)} (_ : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem (centres p) b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
    (_ : IsMeridianHom a e) {c c' : Config (centres p)}
    (_ : ∀ i t, ‖(c.path i t).1‖ < 1) (_ : ∀ i t, ‖(c'.path i t).1‖ < 1)
    (_ : HaveEqualWords ha e c c'), c.Homotopic c'
  | 0, _, _, _, _, _, _, _, c, c', _, _, _ => by
    rw [Config.ext (c := c) (c' := c') fun i => i.elim0]
    exact Config.Homotopic.refl _
  | m + 1, p, b, hb, a, ha, e, he, c, c', hc, hc', H => by
    set k := Fin.last m
    let p₀ : Fin m ↪ openDisc := ⟨fun i => p (k.succAbove i),
      p.injective.comp Fin.succAbove_right_injective⟩
    obtain ⟨e', he', hdel⟩ := Plane.exists_isMeridianHom_delete ha he k
      (bq := ⟨b, Plane.puncturedDisc_subset _ _ b.2⟩) rfl
    have ha₀ : IsArcSystem (fun i => centres p (k.succAbove i)) b fun i => a (k.succAbove i) :=
      Plane.isArcSystem_comp ha Fin.succAbove_right_injective
    -- the sublinks are link homotopic
    have hsub : (c.restrict k.succAbove Fin.succAbove_right_injective).Homotopic
        (c'.restrict k.succAbove Fin.succAbove_right_injective) := by
      refine homotopic_of_longitudeWords (p := p₀)
        (b := ⟨b, Plane.puncturedDisc_subset (centres p) k.succAbove b.2⟩) hb ha₀ he'
        (fun i t => hc _ t) (fun i t => hc' _ t) fun i => ?_
      obtain ⟨w, w', δ, δ', hδ, hδ', hw, hw', hlong, hlong', hcoeff⟩ := H (k.succAbove i)
      refine ⟨_, _, δ.cast rfl rfl, δ'.cast rfl rfl, _, _, hdel w δ hδ hw, hdel w' δ' hδ' hw',
        (hlong.restrict Fin.succAbove_right_injective rfl fun t => rfl).anti (Nat.sub_le _ _),
        (hlong'.restrict Fin.succAbove_right_injective rfl fun t => rfl).anti (Nat.sub_le _ _),
        ?_⟩
      rcases m with _ | m
      · exact i.elim0
      rw [← ReducedFreeGroup.mk_deleteWord_eq_iff, deleteWord_deleteWord, deleteWord_deleteWord,
        ReducedFreeGroup.mk_deleteWord (Fin.last m), ReducedFreeGroup.mk_deleteWord (Fin.last m)]
      refine congrArg _ ?_
      rw [ReducedFreeGroup.mk_deleteWord_eq_iff]
      simpa [k] using hcoeff
    -- so the difference moves only its last strand
    have hinj : Function.Injective fun i => centres p (k.succAbove i) :=
      (centres_injective p).comp Fin.succAbove_right_injective
    have hX : ((c.stack c'.reflect).restrict k.succAbove Fin.succAbove_right_injective).Homotopic
        (Config.straight (fun i => centres p (k.succAbove i))
          (fun _ => Metric.ball_subset_closedBall (centres_mem_ball p _)) hinj) := by
      rw [show (c.stack c'.reflect).restrict k.succAbove Fin.succAbove_right_injective =
        (c.restrict k.succAbove Fin.succAbove_right_injective).stack
          (c'.restrict k.succAbove Fin.succAbove_right_injective).reflect from
        Config.ext fun i t => rfl]
      exact (hsub.stack (Config.Homotopic.refl _)).trans
        (Config.stack_reflect_homotopic_straight (fun i => centres_mem_ball p _) hinj _)
    obtain ⟨Y, hXY, hY⟩ := Config.exists_others_straight (centres_mem_ball p) k hinj hX
    have hYs : ∀ j, j ≠ k → ∀ t, (Y.path j t).1 = centres p j := fun j hj t =>
      congrArg Prod.fst (hY j hj t)
    -- its last strand has trivial value
    have key : ∀ g : Fin m → Fin (m + 1), g = k.succAbove →
        ∃ (bq : puncturedDisc fun i => centres p (g i)) (e₀ : FreeGroup (Fin m) →*
          (FundamentalGroup (puncturedDisc fun i => centres p (g i)) bq)ᵐᵒᵖ)
          (aq : Fin m → C(I, ℂ)) (hbq : (bq : ℂ) = b),
        IsArcSystem (fun i => centres p (g i)) bq aq ∧ IsMeridianHom aq e₀ ∧
        ∀ (v : FreeGroup (Fin (m + 1))) (η : Path (b : ℂ) b)
          (hη : ∀ t, η t ∈ puncturedDisc (centres p)), e v = Plane.loopClass η hη →
          e₀ (ReducedFreeGroup.deleteWord k v) =
            Plane.loopClass (η.cast hbq hbq) fun t => Plane.puncturedDisc_subset _ g (hη t) := by
      rintro _ rfl
      exact ⟨_, e', _, rfl, ha₀, he', hdel⟩
    obtain ⟨bq, e₀, aq, hbq, haq, he₀, hdel₀⟩ := key Fin.castSucc Fin.succAbove_last.symm
    obtain ⟨l, hl, hnd, hall⟩ := exists_sorted_list fun i : Fin m => centres p i.castSucc
    obtain ⟨w, w', δ, δ', hδ, hδ', hw, hw', hlong, hlong', hcoeff⟩ := H k
    let γ : Path (bq : ℂ) (centres p k) := (Plane.arcPath ha k).cast hbq rfl
    have hd : ∀ {c₀ : Config (centres p)} {δ₀ : Path (b : ℂ) b},
        c₀.IsLongitudeWord k (Plane.arcPath ha k) δ₀ m →
        c₀.IsLongitudeWord k γ (δ₀.cast hbq hbq) m := by
      rintro c₀ δ₀ ⟨T, x, lam, ω, hT, hlam, hω, hmem⟩
      exact ⟨T, x, lam, ω, hT, fun t => (hlam t).trans (by
        simp only [Config.longitudeLoop, Path.trans_apply, γ]
        split_ifs <;> simp [Path.segment_apply, hbq]), hω, hmem⟩
    have hval := (pathValue_horizontal_eq_one_iff (p := centres p)
      (fun i => mem_ball_zero_iff.1 (centres_mem_ball p _)) (hbq ▸ hb) haq he₀ hl hnd hall
      (fun i t => hc _ t) (fun i t => hc' _ t)
      (fun i t => hYs _ (Fin.castSucc_lt_last i).ne t) hXY.symm (γ := γ)
      (fun t i => Plane.arcPath_ne ha (Fin.castSucc_lt_last i).ne t) _ _
      (hdel₀ w δ hδ hw) (hdel₀ w' δ' hδ' hw') (hd hlong) (hd hlong')).2
      ((ReducedFreeGroup.mk_deleteWord_eq_iff k).2 hcoeff)
    have hη : ∀ t, Y.horizontal k t ∈ otherFree p k := Y.horizontal_mem hYs
    have h1 : ConfigClass.mk c * (ConfigClass.mk c')⁻¹ = 1 := by
      show ConfigClass.mk (c.stack c'.reflect) = 1
      rw [ConfigClass.mk_eq_mk_iff.2 hXY, mk_eq_loopConfigClass hYs (Path.HomotopicIn.refl hη)]
      exact loopConfigClass_eq_one_of_value hl hnd hall _ _ hval
    exact ConfigClass.mk_eq_mk_iff.1 (mul_inv_eq_one.1 h1)

/-- A Milnor invariant is a coefficient of a longitude word. -/
theorem exists_word_of_isMilnorInvariant {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    {L : Fin n → ℝ → ℂ × ℝ} (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    {J : List (Fin n)} {j : Fin n} {μ : ℤ} (h : IsMilnorInvariant p b a L J j μ) :
    ∃ (w : FreeGroup (Fin n)) (δ : Path (b : ℂ) b) (hδ : ∀ t, δ t ∈ puncturedDisc p),
      e w = Plane.loopClass δ hδ ∧
      (Config.ofSmooth hL hp).IsLongitudeWord j (Plane.arcPath ha j) δ J.length ∧
      FreeGroup.magnusSubwordCoeff J w = μ := by
  obtain ⟨-, w, ⟨-, -, -, e', ι, K, τ, l, he', hι, -, hK0, hKe, hKm, hl, -, hmem⟩, hμ⟩ := h
  obtain rfl := Plane.isMeridianHom_unique ha he he'
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MulOpposite.unop (e w)))
  have hew : e w = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    (congrArg MulOpposite.op hγ.symm :)
  refine ⟨w, γ.map continuous_subtype_val, fun t => (γ t).2, ?_, ?_, hμ⟩
  · rw [hew]; rfl
  · rw [hew] at hmem
    exact isLongitudeWord_of_isParallel hL ha hp hb ⟨hK0, hKe, hKm⟩ hl
      (ω := γ.map ι.continuous) (δ := γ.map continuous_subtype_val) (fun t => hι (γ t)) hmem

/-- Link homotopy of smooth string links is that of their configurations. -/
theorem homotopic_ofSmooth_iff {n : ℕ} {p : Fin n → ℂ} {L L' : Fin n → ℝ → ℂ × ℝ}
    (hL : IsSmoothStringLink p L) (hL' : IsSmoothStringLink p L') (hp : ∀ i, ‖p i‖ < 1) :
    (Config.ofSmooth hL hp).Homotopic (Config.ofSmooth hL' hp) ↔ LinkHomotopic p L L' := by
  have hcurve : ∀ {L₀} (h₀ : IsSmoothStringLink p L₀) (i : Fin n) (s : ℝ),
      s ∈ Icc (0 : ℝ) 1 → (Config.ofSmooth h₀ hp).curve i s = L₀ i s := fun h₀ i s hs =>
    Config.curve_coe (Config.ofSmooth h₀ hp) i ⟨s, hs⟩
  constructor <;> rintro ⟨G, h1, h2, h3, h4, h5⟩ <;>
    refine ⟨G, h1, h2, h3, fun i s hs => ?_, h5⟩
  · rw [← hcurve hL i s hs, ← hcurve hL' i s hs]; exact h4 i s hs
  · rw [hcurve hL i s hs, hcurve hL' i s hs]; exact h4 i s hs

/-- **The value of a non-repeating invariant is a link-homotopy invariant.** -/
theorem isMilnorInvariant_eq_of_linkHomotopic {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {L L' : Fin n → ℝ → ℂ × ℝ} (hL : IsSmoothStringLink p L) (hL' : IsSmoothStringLink p L')
    (h : LinkHomotopic p L L') {J : List (Fin n)} {j : Fin n} (hJ : (J ++ [j]).Nodup) {μ μ' : ℤ}
    (hμ : IsMilnorInvariant p b a L J j μ) (hμ' : IsMilnorInvariant p b a L' J j μ') : μ = μ' := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  obtain ⟨w, δ, hδ, hw, hlong, rfl⟩ := exists_word_of_isMilnorInvariant hb ha he hL hp hμ
  obtain ⟨w', δ', hδ', hw', hlong', rfl⟩ := exists_word_of_isMilnorInvariant hb ha he hL' hp hμ'
  exact magnusSubwordCoeff_eq_of_homotopic hp hb ha he (Config.norm_ofSmooth_lt hL hp)
    (Config.norm_ofSmooth_lt hL' hp) ((homotopic_ofSmooth_iff hL hL' hp).2 h) hJ le_rfl hδ hδ'
    hw hw' hlong hlong'

/-- Every strand has a longitude word. -/
theorem exists_longitudeWord {n : ℕ} {p : Fin n → ℂ} {b : puncturedDisc p}
    (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    {L : Fin n → ℝ → ℂ × ℝ} (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) (j : Fin n) :
    ∃ (w : FreeGroup (Fin n)) (δ : Path (b : ℂ) b) (hδ : ∀ t, δ t ∈ puncturedDisc p),
      e w = Plane.loopClass δ hδ ∧
      (Config.ofSmooth hL hp).IsLongitudeWord j (Plane.arcPath ha j) δ (n - 1) ∧
      ∀ J : List (Fin n), J ≠ [] → J.length ≤ n - 1 →
        IsMilnorInvariant p b a L J j (FreeGroup.magnusSubwordCoeff J w) := by
  obtain ⟨w, -, -, -, e', ι, K, τ, l, he', hι, hτ, hK0, hKe, hKm, hl, hexp, hmem⟩ :=
    exists_isZeroFramedLongitudeWord b hb ha hL j (n - 1)
  obtain rfl := Plane.isMeridianHom_unique ha he he'
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MulOpposite.unop (e w)))
  have hew : e w = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    (congrArg MulOpposite.op hγ.symm :)
  refine ⟨w, γ.map continuous_subtype_val, fun t => (γ t).2, by rw [hew]; rfl, ?_,
    fun J hJ hlen => ⟨hJ, w, ⟨hb, ha, hL, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, hexp,
      Subgroup.lowerCentralSeries_antitone _ hlen hmem⟩, rfl⟩⟩
  have hmem' := hmem
  rw [hew] at hmem'
  exact isLongitudeWord_of_isParallel hL ha hp hb ⟨hK0, hKe, hKm⟩ hl
    (ω := γ.map ι.continuous) (δ := γ.map continuous_subtype_val) (fun t => hι (γ t)) hmem'

/-- **String links with the same non-repeating invariants are link homotopic.** -/
theorem linkHomotopic_of_milnorInvariant_eq {n : ℕ} {p : Fin n ↪ openDisc}
    {b : puncturedDisc (centres p)} (hb : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)}
    (ha : IsArcSystem (centres p) b a) {L L' : Fin n → ℝ → ℂ × ℝ}
    (hL : IsSmoothStringLink (centres p) L) (hL' : IsSmoothStringLink (centres p) L')
    (h : ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup → ∀ μ μ' : ℤ,
      IsMilnorInvariant (centres p) b a L J j μ → IsMilnorInvariant (centres p) b a L' J j μ' →
        μ = μ') :
    LinkHomotopic (centres p) L L' := by
  have hp : ∀ i, ‖centres p i‖ < 1 := fun i => mem_ball_zero_iff.1 (centres_mem_ball p i)
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  refine (homotopic_ofSmooth_iff hL hL' hp).1 (homotopic_of_longitudeWords hb ha he
    (Config.norm_ofSmooth_lt hL hp) (Config.norm_ofSmooth_lt hL' hp) fun j => ?_)
  obtain ⟨w, δ, hδ, hw, hlong, hμ⟩ := exists_longitudeWord hb ha he hL hp j
  obtain ⟨w', δ', hδ', hw', hlong', hμ'⟩ := exists_longitudeWord hb ha he hL' hp j
  refine ⟨w, w', δ, δ', hδ, hδ', hw, hw', hlong, hlong', fun v hv hj => ?_⟩
  rcases eq_or_ne v [] with rfl | hv0
  · rw [FreeGroup.magnusCoeff_nil, FreeGroup.magnusCoeff_nil]
  · have hlen : v.length ≤ n - 1 := by
      have := (List.nodup_cons.2 ⟨hj, hv⟩).length_le_card
      rw [List.length_cons, Fintype.card_fin] at this
      omega
    refine h v j hv0 ?_ _ _ (hμ v hv0 hlen) (hμ' v hv0 hlen)
    rw [List.nodup_append]
    exact ⟨hv, List.nodup_singleton j, fun x hx y hy e => hj (by
      rw [List.mem_singleton] at hy; exact hy ▸ e ▸ hx)⟩

end LinkHomotopy

end
