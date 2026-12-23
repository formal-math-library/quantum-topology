/-
The closed curve of two dual circles that bound discs dies after surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs

/-!
# Dual circles that bound discs

Let two dual circles of a cut bound discs in a handlebody. Followed from one side of the cut to the
other, and back along the other one, they form a closed curve off the cut that dies in the
handlebody. On the capped surface it is the closed curve of the two arcs.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_tied`: the loop of two dual circles;
* `FurtherProofs.FloerNaturality.Cut.Adds.near`.
-/

noncomputable section

open Set Filter Topology Canon CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Loops

variable {X : Type*} [TopologicalSpace X]

/-- The class of a path as an arrow. -/
def arrow {x y : X} (p : Path x y) : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩ :=
  Path.Homotopic.Quotient.mk p

/-- Homotopic paths are one arrow. -/
theorem arrow_eq {x y : X} {p q : Path x y} (h : p.Homotopic q) : arrow p = arrow q :=
  Path.Homotopic.Quotient.eq.2 h

@[simp] theorem arrow_trans {x y z : X} (p : Path x y) (q : Path y z) :
    arrow (p.trans q) = arrow p ≫ arrow q := rfl

@[simp] theorem arrow_symm {x y : X} (p : Path x y) : arrow p.symm = inv (arrow p) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The image of a loop made of six paths. -/
theorem arrow_map_closing {Y : Type*} [TopologicalSpace Y] {φ : X → Y} (hφ : Continuous φ)
    {w x x' y y' : X} (v : Path w x) (b : Path x y) (n : Path y y') (b' : Path x' y')
    (m : Path x' x) :
    arrow ((((((v.trans b).trans n).trans b'.symm).trans m).trans v.symm).map hφ) =
      ((((arrow (v.map hφ) ≫ arrow (b.map hφ)) ≫ arrow (n.map hφ)) ≫ inv (arrow (b'.map hφ))) ≫
        arrow (m.map hφ)) ≫ inv (arrow (v.map hφ)) := by
  simp only [Path.map_trans, ← Path.map_symm, arrow_trans, arrow_symm]

/-- Two tied loops, one after the other one backwards, in six pieces. -/
theorem arrow_tied_comp_inv {w x x' y y' : X} (v : Path w x) (b : Path x y) (r : Path y x)
    (j : Path x x') (b' : Path x' y') (r' : Path y' x') :
    arrow ((v.trans (b.trans r)).trans v.symm) ≫ Groupoid.inv
        (arrow (((v.trans j).trans (b'.trans r')).trans (v.trans j).symm)) =
      ((((arrow v ≫ arrow b) ≫ arrow r ≫ arrow j ≫ inv (arrow r')) ≫ inv (arrow b')) ≫
        inv (arrow j)) ≫ inv (arrow v) := by
  simp [Groupoid.inv_eq_inv]

/-- Loops once round a closed curve die together. -/
theorem tied_mem_of_tied_mem {w : X} {M : Subgroup (FundamentalGroup X w)} (hM : M.Normal)
    {γ : ℝ → X} (hγ : Continuous γ) (hper : Function.Periodic γ 1) {x y : X} {p : Path x x}
    {l : Path y y} {s a : ℝ} (η : Path s (s + 1)) (θ : Path a (a + 1)) (hp : ∀ t, p t = γ (η t))
    (hl : ∀ t, l t = γ (θ t)) (u : Path w x) (v : Path w y)
    (h : FundamentalGroup.fromPath (.mk ((u.trans p).trans u.symm)) ∈ M) :
    FundamentalGroup.fromPath (.mk ((v.trans l).trans v.symm)) ∈ M := by
  obtain rfl : γ s = x := by simpa using (hp 0).symm
  obtain rfl : γ a = y := by simpa using (hl 0).symm
  let k : Path (γ s) (γ a) := (Path.segment s a).map hγ
  have hk : ((k.trans l).trans k.symm).Homotopic p := by
    have h1 := ((SimplyConnectedSpace.paths_homotopic
      (((Path.segment s a).trans θ).trans (Path.segment (a + 1) (s + 1)))
      η).map ⟨γ, hγ⟩).pathCast rfl (hper s).symm
    have e1 : (k.trans l).trans k.symm =
        ((((Path.segment s a).trans θ).trans (Path.segment (a + 1) (s + 1))).map hγ).cast rfl
          (hper s).symm := by
      refine Path.ext (funext fun t => ?_)
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
      split_ifs
      · rfl
      · exact hl _
      · refine (hper _).symm.trans (congrArg γ ?_)
        simp [AffineMap.lineMap_apply]
        ring
    have e2 : p = (η.map hγ).cast rfl (hper s).symm := Path.ext (funext hp)
    rw [e1, e2]
    exact h1
  have key : arrow ((v.trans l).trans v.symm) = arrow (v.trans (k.symm.trans u.symm)) ≫
      arrow ((u.trans p).trans u.symm) ≫ inv (arrow (v.trans (k.symm.trans u.symm))) := by
    simp only [arrow_trans, arrow_symm, ← arrow_eq hk]
    simp
  rw [← Groupoid.inv_eq_inv] at key
  have h2 : arrow (v.trans (k.symm.trans u.symm)) ≫ arrow ((u.trans p).trans u.symm) ≫
      Groupoid.inv (arrow (v.trans (k.symm.trans u.symm))) ∈ M := hM.conj_mem' _ h _
  rwa [← key] at h2

/-- One path after another in a set. -/
theorem trans_mem {x y z : X} {S : Set X} {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- Paths in an embedded simply connected space with the same ends are homotopic. -/
theorem homotopic_of_mem_range {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {d : E → X}
    (hd : IsEmbedding d) {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ range d)
    (hq : ∀ t, q t ∈ range d) : p.Homotopic q := by
  have : SimplyConnectedSpace (range d) :=
    hd.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hx : x ∈ range d := by simpa using hp 0
  have hy : y ∈ range d := by simpa using hp 1
  let P (p : Path x y) (hp : ∀ t, p t ∈ range d) : Path (⟨x, hx⟩ : range d) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk hp
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  exact (SimplyConnectedSpace.paths_homotopic (P p hp) (P q hq)).map
    ⟨Subtype.val, continuous_subtype_val⟩

end Loops

variable {F : BasedSurface} {K : Cut F}

/-- A closed curve bounds in a handlebody if and only if a given loop once round it dies. -/
theorem Body.bounds_iff_tied_mem {M : Body F} (hM : M.Normal) {γ : SimpleClosedCurve (𝓡 2) F}
    {y : F} (l : Path y y) {a : ℝ} (θ : Path a (a + 1)) (hl : ∀ t, l t = γ (θ t))
    (v : Path F.point y) :
    M.Bounds γ ↔ FundamentalGroup.fromPath (.mk ((v.trans l).trans v.symm)) ∈ M := by
  have hc := γ.contMDiff_toFun.continuous
  let η : Path (0 : ℝ) (0 + 1) := Path.segment 0 (0 + 1)
  have hη : ∀ t : I, η t = t := fun t => by simp [η, AffineMap.lineMap_apply]
  constructor
  · rintro ⟨u, p, hp, h⟩
    exact tied_mem_of_tied_mem hM hc γ.periodic η θ (fun t => by rw [hp, hη]) hl u v h
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
    have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let p : Path (γ 0) (γ 0) := (η.map hc).cast rfl (γ.periodic 0).symm
    have hp : ∀ t, p t = γ (η t) := fun t => rfl
    exact fun h => ⟨PathConnectedSpace.somePath _ _, p, fun t => by rw [hp, hη],
      tied_mem_of_tied_mem hM hc γ.periodic θ η hl hp v _ h⟩

/-- A dual circle run from the first side of the cut to the second one. -/
theorem Cut.Dual.exists_periodic_param (e : K.Dual) : ∃ d : ℝ → F, Continuous d ∧
    Function.Periodic d 1 ∧ (∀ t, d t ∈ e.curve.range) ∧ d 0 ∈ K.curve.range ∧
    (∀ t ∈ Ioo 0 1, d t ∉ K.curve.range) ∧
    Tendsto (fun t => K.cap.toFun (d t)) (𝓝[>] 0) (𝓝 (K.cap.disc₁ 0)) ∧
    Tendsto (fun t => K.cap.toFun (d t)) (𝓝[<] 0) (𝓝 (K.cap.disc₂ 0)) ∧
    ∀ M : Body F, M.Normal → ∀ {y : F} (l : Path y y) {a : ℝ} (θ : Path a (a + 1)),
      (∀ t, l t = d (θ t)) → ∀ v : Path F.point y, M.Bounds e.curve ↔
        FundamentalGroup.fromPath (.mk ((v.trans l).trans v.symm)) ∈ M := by
  obtain ⟨x, hx⟩ := e.crossing
  obtain ⟨hxK, s, rfl⟩ : x ∈ K.curve.range ∩ e.curve.range := hx ▸ rfl
  have hc := e.curve.contMDiff_toFun.continuous
  have hoff : ∀ t, e.curve t ∈ K.curve.range → ∃ n : ℤ, t = s + n := fun t ht =>
    e.curve.injective_mod s t (mem_singleton_iff.1 (hx ▸ ⟨ht, t, rfl⟩ : e.curve t ∈ _)).symm
  obtain ⟨a, b, hab, hne, h1, h2⟩ := K.cap.exists_ends e.isTransverse hxK
  have hT : ∀ {f : ℝ → ℝ} {A B : Set ℝ}, Continuous f → f 0 = s → MapsTo f A B →
      Tendsto f (𝓝[A] 0) (𝓝[B] s) := fun hf h0 hm =>
    h0 ▸ hf.continuousWithinAt.tendsto_nhdsWithin hm
  have hn : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ n : ℤ, t ≠ n := fun t ht n h => by
    subst h
    have h0 : 0 < n := by exact_mod_cast ht.1
    have h1 : n < 1 := by exact_mod_cast ht.2
    omega
  rcases pair_eq_pair_iff.1 (show ({K.cap.disc₁ 0, K.cap.disc₂ 0} : Set _) = {a, b} from hab) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun t => e.curve (s + t), hc.comp (by fun_prop), fun t => ?_, fun t => ⟨_, rfl⟩,
      by simpa using hxK, fun t ht h => ?_,
      h1.comp (hT (by fun_prop) (add_zero s) fun t ht => lt_add_of_pos_right s ht),
      h2.comp (hT (by fun_prop) (add_zero s) fun t ht => add_lt_of_neg_right s ht),
      fun M hM y l a θ hl v => Body.bounds_iff_tied_mem hM l (a := s + a)
        ((θ.map (continuous_const_add s)).cast rfl (add_assoc _ _ _)) hl v⟩
    · change e.curve (s + (t + 1)) = _
      rw [← add_assoc]
      exact e.curve.periodic _
    · obtain ⟨n, h⟩ := hoff _ h
      exact hn t ht n (add_left_cancel h)
  · refine ⟨fun t => e.curve (s - t), hc.comp (by fun_prop), fun t => ?_, fun t => ⟨_, rfl⟩,
      by simpa using hxK, fun t ht h => ?_,
      h2.comp (hT (by fun_prop) (sub_zero s) fun t ht => sub_lt_self s ht),
      h1.comp (hT (by fun_prop) (sub_zero s) fun t (ht : t < 0) => show s < s - t by linarith),
      fun M hM y l a θ hl v => ?_⟩
    · exact (e.curve.periodic _).symm.trans (congrArg e.curve (by ring))
    · obtain ⟨n, h⟩ := hoff _ h
      exact hn t ht (-n) (by push_cast; linarith)
    · have key : arrow ((v.trans l).trans v.symm) =
          Groupoid.inv (arrow ((v.trans l.symm).trans v.symm)) := by
        simp [Groupoid.inv_eq_inv]
      exact (Body.bounds_iff_tied_mem hM l.symm (a := s - (a + 1))
        ((θ.symm.map (f := fun x => s - x) (by fun_prop)).cast rfl (by ring)) (fun t => hl _)
          v).trans (M.inv_mem_iff.symm.trans (iff_of_eq (congrArg (· ∈ M) key.symm)))

variable (K) in
/-- The surface less the circle of the cut, mapped to the capped surface. -/
def Cut.toCap : C({x : F // x ∉ K.curve.range}, K.cap.surface.carrier) :=
  ⟨fun x => K.cap.toFun x, K.cap.contMDiffOn_toFun.continuousOn.domRestrict⟩

variable (K) in
/-- A point of the band off the circle. -/
def Cut.bandPoint (q : ℝ × ℝ) (hq : q.2 ≠ 0) : {x : F // x ∉ K.curve.range} :=
  ⟨K.cap.band q, fun ⟨t, ht⟩ => hq (K.cap.isAnnularBand_band.injective_mod _ _
    ((K.cap.band_core t).trans ht)).1.symm⟩

/-- The arc of a dual circle in three pieces: inside the first new disc, off the circle, inside the
second new disc. The middle piece and a path across the band form the dual circle. -/
theorem Cut.Dual.exists_pieces (e : K.Dual) : ∃ (q q' : ℝ × ℝ) (hq : 0 < q.2) (hq' : q'.2 < 0)
    (b : Path (K.bandPoint q hq.ne') (K.bandPoint q' hq'.ne)) (r : Path q' q)
    (a : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0))
    (r₁ : Path (K.cap.disc₁ 0) (K.toCap (K.bandPoint q hq.ne')))
    (r₂ : Path (K.toCap (K.bandPoint q' hq'.ne)) (K.cap.disc₂ 0)),
    (∀ t, a t ∈ e.arc) ∧ (∀ t, r₁ t ∈ range K.cap.disc₁) ∧ (∀ t, r₂ t ∈ range K.cap.disc₂) ∧
    a.Homotopic ((r₁.trans (b.map K.toCap.continuous)).trans r₂) ∧
    ∀ M : Body F, M.Normal → ∀ v : Path F.point (K.cap.band q), M.Bounds e.curve ↔
      FundamentalGroup.fromPath (.mk ((v.trans ((b.map continuous_subtype_val).trans
        (r.map K.cap.isAnnularBand_band.contMDiff.continuous))).trans v.symm)) ∈ M := by
  obtain ⟨d, hd, hper, hde, ⟨t₀, ht₀⟩, hoff, h1, h2, hM⟩ := e.exists_periodic_param
  have hb := K.cap.isAnnularBand_band
  obtain ⟨φ, hφ0, hφ⟩ := hb.isLocalDiffeomorph.isLocalHomeomorph (t₀, 0)
  have hd0 : d 0 ∈ φ.target := by
    rw [← ht₀, ← K.cap.band_core, hφ]
    exact φ.map_source hφ0
  have h1' := eventually_nhdsWithin_iff.1 (h1.eventually
    (K.cap.isLocalDiffeomorph_disc₁.isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds ⟨0, rfl⟩))
  have h2' := eventually_nhdsWithin_iff.1 (h2.eventually
    (K.cap.isLocalDiffeomorph_disc₂.isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds ⟨0, rfl⟩))
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff_ball.1
    ((hd.continuousAt.eventually (φ.open_target.mem_nhds hd0)).and (h1'.and h2'))
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε > 0, ε < δ ∧ ε < 1 / 2 :=
    ⟨min (δ / 2) (1 / 4), by positivity, by linarith [min_le_left (δ / 2) (1 / 4)],
      by linarith [min_le_right (δ / 2) (1 / 4)]⟩
  replace hall : ∀ t, |t| ≤ ε → d t ∈ φ.target ∧ (0 < t → K.cap.toFun (d t) ∈ range K.cap.disc₁) ∧
      (t < 0 → K.cap.toFun (d t) ∈ range K.cap.disc₂) := fun t ht =>
    hall t (by simpa using ht.trans_lt hεδ)
  have hφd : ∀ t, |t| ≤ ε → K.cap.band (φ.symm (d t)) = d t := fun t ht => by
    rw [hφ]
    exact φ.right_inv (hall t ht).1
  have hdisj : ∀ x ∈ range K.cap.disc₁, x ∉ range K.cap.disc₂ := fun x hx =>
    Set.disjoint_left.1 K.cap.disjoint_discs hx
  set q := φ.symm (d ε) with hqdef
  set q' := φ.symm (d (-ε)) with hqdef'
  have hbq : K.cap.band q = d ε := hφd ε (abs_of_pos hε).le
  have hbq' : K.cap.band q' = d (-ε) := hφd (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hdε' : d (1 - ε) = d (-ε) := by
    rw [sub_eq_neg_add]
    exact hper _
  have hcore : ∀ {p : ℝ × ℝ} {t : ℝ}, t ∈ Ioo 0 1 → K.cap.band p = d t → p.2 ≠ 0 :=
    fun {p t} ht hp h0 => hoff t ht ⟨p.1, by rw [← K.cap.band_core, ← h0]; exact hp⟩
  have hq : 0 < q.2 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hcore ⟨hε, by linarith⟩ hbq).symm
    refine hdisj _ ((hall ε (abs_of_pos hε).le).2.1 hε) ?_
    rw [← hbq, K.cap.toFun_band_neg q h]
    exact ⟨_, rfl⟩
  have hq' : q'.2 < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_)
      (hcore ⟨by linarith, by linarith⟩ (hbq'.trans hdε'.symm))
    refine hdisj _ ?_ ((hall (-ε) (by rw [abs_neg, abs_of_pos hε])).2.2 (neg_neg_of_pos hε))
    rw [← hbq', K.cap.toFun_band_pos q' h]
    exact ⟨_, rfl⟩
  -- the arc
  have hcont : ContinuousOn (fun t => K.cap.toFun (d t)) (Ioo 0 1) :=
    K.cap.contMDiffOn_toFun.continuousOn.comp hd.continuousOn hoff
  have h2₁ : Tendsto (fun t => K.cap.toFun (d t)) (𝓝[<] 1) (𝓝 (K.cap.disc₂ 0)) := by
    have hs : Tendsto (fun t : ℝ => t - 1) (𝓝[<] 1) (𝓝[<] 0) := by
      have := (continuous_sub_right (1 : ℝ)).continuousWithinAt (s := Iio 1) (x := 1)
      have := this.tendsto_nhdsWithin (t := Iio 0) fun t ht => sub_neg.2 ht
      rwa [sub_self] at this
    refine (h2.comp hs).congr fun t => ?_
    rw [Function.comp_apply, ← hper (t - 1), sub_add_cancel]
  let f : ℝ → K.cap.surface.carrier :=
    IccExtend zero_le_one fun t : I => extendFrom (Ioo 0 1) (fun t => K.cap.toFun (d t)) t
  have hf : Continuous f := Continuous.Icc_extend'
    (continuousOn_Icc_extendFrom_Ioo hcont h1 h2₁).domRestrict
  have hf0 : f 0 = K.cap.disc₁ 0 :=
    (IccExtend_left _ _).trans (eq_lim_at_left_extendFrom_Ioo one_pos h1)
  have hf1 : f 1 = K.cap.disc₂ 0 :=
    (IccExtend_right _ _).trans (eq_lim_at_right_extendFrom_Ioo one_pos h2₁)
  have hft : ∀ t ∈ Ioo (0 : ℝ) 1, f t = K.cap.toFun (d t) := fun t ht =>
    (IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)).trans (extendFrom_extends hcont t ht)
  have hl : ∀ x y t : ℝ, AffineMap.lineMap x y t = x + t * (y - x) := fun x y t => by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
    ring
  have hline : ∀ t : I, AffineMap.lineMap ε (1 - ε) (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t => by
    rw [hl]
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hline' : ∀ t : I, |AffineMap.lineMap (-ε) ε (t : ℝ)| ≤ ε := fun t => by
    rw [hl, abs_le]
    constructor <;> nlinarith [t.2.1, t.2.2]
  let b : Path (K.bandPoint q hq.ne') (K.bandPoint q' hq'.ne) :=
    { toFun := fun t => ⟨d (AffineMap.lineMap ε (1 - ε) (t : ℝ)), hoff _ (hline t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((congrArg d (by simp)).trans hbq.symm)
      target' := Subtype.ext ((congrArg d (by simp)).trans (hdε'.trans hbq'.symm)) }
  let r : Path q' q :=
    { toFun := fun t => φ.symm (d (AffineMap.lineMap (-ε) ε (t : ℝ)))
      continuous_toFun := φ.continuousOn_symm.comp_continuous (by fun_prop) fun t =>
        (hall _ (hline' t)).1
      source' := by simp [hqdef']
      target' := by simp [hqdef] }
  have he : K.toCap (K.bandPoint q hq.ne') = f ε :=
    (congrArg K.cap.toFun hbq).trans (hft ε ⟨hε, by linarith⟩).symm
  have he' : K.toCap (K.bandPoint q' hq'.ne) = f (1 - ε) :=
    (congrArg K.cap.toFun (hbq'.trans hdε'.symm)).trans (hft _ ⟨by linarith, by linarith⟩).symm
  refine ⟨q, q', hq, hq', b, r, ((Path.segment 0 1).map hf).cast hf0.symm hf1.symm,
    ((Path.segment 0 ε).map hf).cast hf0.symm he,
    ((Path.segment (1 - ε) 1).map hf).cast he' hf1.symm, fun t => ?_, fun t => ?_, fun t => ?_, ?_,
    fun M hMn v => ?_⟩
  · change f (AffineMap.lineMap (0 : ℝ) 1 (t : ℝ)) ∈ _
    rw [hl, sub_zero, mul_one, zero_add]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · exact .inl (.inl (h0 ▸ hf0))
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · exact .inl (.inr (h1.symm ▸ hf1))
    · exact .inr ⟨d t, ⟨hde _, hoff _ ⟨h0, h1⟩⟩, (hft _ ⟨h0, h1⟩).symm⟩
  · change f (AffineMap.lineMap (0 : ℝ) ε (t : ℝ)) ∈ _
    rw [hl, sub_zero, zero_add]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0, zero_mul, hf0]
      exact ⟨0, rfl⟩
    · have hp := mul_pos h0 hε
      have hle : t * ε ≤ ε := mul_le_of_le_one_left hε.le t.2.2
      rw [hft _ ⟨hp, by linarith⟩]
      exact (hall _ (by rwa [abs_of_pos hp])).2.1 hp
  · change f (AffineMap.lineMap (1 - ε) 1 (t : ℝ)) ∈ _
    rw [hl]
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · rw [h1, one_mul, add_sub_cancel, hf1]
      exact ⟨0, rfl⟩
    · have hp : 0 < (1 - t) * ε := mul_pos (sub_pos.2 h1) hε
      have hle : (1 - t) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith [t.2.1])
      have hs : 1 - ε + t * (1 - (1 - ε)) = -((1 - t) * ε) + 1 := by ring
      rw [hs, hft _ ⟨by linarith, by linarith⟩, hper]
      exact (hall _ (by rwa [abs_neg, abs_of_pos hp])).2.2 (neg_neg_of_pos hp)
  · have h := ((SimplyConnectedSpace.paths_homotopic (Path.segment (0 : ℝ) 1)
      (((Path.segment 0 ε).trans (Path.segment ε (1 - ε))).trans
        (Path.segment (1 - ε) 1))).map ⟨f, hf⟩).pathCast hf0.symm hf1.symm
    have heq : ∀ {p p' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)}, (∀ t, p t = p' t) →
        p.Homotopic p' := fun h => Path.ext (funext h) ▸ .refl _
    refine h.trans (heq fun t => ?_)
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · rfl
    · exact hft _ (hline _)
    · rfl
  · refine hM M hMn _ ((Path.segment ε (1 - ε)).trans (Path.segment (1 - ε) (ε + 1)))
      (fun t => ?_) v
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · refine (Path.trans_apply _ _ t).trans ((dif_pos ht).trans ?_)
      rw [Path.trans_apply, dif_pos ht]
      rfl
    · refine (Path.trans_apply _ _ t).trans ((dif_neg ht.not_ge).trans ?_)
      rw [Path.trans_apply, dif_neg ht.not_ge]
      refine (hφd _ (hline' _)).trans ((hper _).symm.trans (congrArg d ?_))
      simp only [Path.segment_apply, hl]
      ring

/-- The height along a segment in the plane. -/
theorem segment_snd (q q' : ℝ × ℝ) (t : I) :
    (Path.segment q q' t).2 = (1 - (t : ℝ)) • q.2 + (t : ℝ) • q'.2 := by
  simp [AffineMap.lineMap_apply]
  ring

/-- A segment between two points of positive height has positive height. -/
theorem segment_snd_pos {q q' : ℝ × ℝ} (h : 0 < q.2) (h' : 0 < q'.2) (t : I) :
    0 < (Path.segment q q' t).2 := by
  rw [segment_snd]
  exact (convex_Ioi (0 : ℝ)) h h' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

/-- A segment between two points of negative height has negative height. -/
theorem segment_snd_neg {q q' : ℝ × ℝ} (h : q.2 < 0) (h' : q'.2 < 0) (t : I) :
    (Path.segment q q' t).2 < 0 := by
  rw [segment_snd]
  exact (convex_Iio (0 : ℝ)) h h' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

variable (K) in
/-- The segment between two points of the band on one side of the circle. -/
def Cut.bandSegment (q q' : ℝ × ℝ) (h : 0 < q.2 * q'.2) :
    Path (K.bandPoint q (left_ne_zero_of_mul h.ne'))
      (K.bandPoint q' (right_ne_zero_of_mul h.ne')) where
  toFun t := K.bandPoint (Path.segment q q' t) ((mul_pos_iff.1 h).elim
    (fun h => (segment_snd_pos h.1 h.2 t).ne') fun h => (segment_snd_neg h.1 h.2 t).ne)
  continuous_toFun := (K.cap.isAnnularBand_band.contMDiff.continuous.comp
    (Path.segment q q').continuous).subtype_mk _
  source' := Subtype.ext (congrArg K.cap.band (Path.segment q q').source)
  target' := Subtype.ext (congrArg K.cap.band (Path.segment q q').target)

/-- **Two dual circles**, one after the other one backwards, form a loop off the circle of the cut.
On the capped surface it is the closed curve of the two arcs. -/
theorem Cut.Dual.exists_tied (e : K.Dual) : ∃ (x : FundamentalGroup F F.point)
    (u : Path K.base.point (K.cap.disc₁ 0)) (a : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)),
    (∀ t, a t ∈ e.arc) ∧ (∀ M : Body F, M.Normal → (M.Bounds e.curve ↔ x ∈ M)) ∧
    ∀ e' : K.Dual, ∃ (x' : FundamentalGroup F F.point)
      (a' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)) (p : Path F.point F.point)
      (q : Path K.base.point K.base.point),
      (∀ t, a' t ∈ e'.arc) ∧ (∀ M : Body F, M.Normal → (M.Bounds e'.curve ↔ x' ∈ M)) ∧
        (∀ t, p t ∉ K.curve.range) ∧ (∀ t, q t = K.cap.toFun (p t)) ∧
          x'⁻¹ * x = FundamentalGroup.fromPath (.mk p) ∧
            q.Homotopic (((u.trans a).trans a'.symm).trans u.symm) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, b, r, a, r₁, r₂, ha, hr₁, hr₂, hab, hMe⟩ := e.exists_pieces
  have hband := K.cap.isAnnularBand_band.contMDiff.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace {x : F // x ∉ K.curve.range} := isPathConnected_iff_pathConnectedSpace.1
    (K.curve.isCompact_range.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 K.isConnected)
  let v : Path (⟨F.point, K.notMem⟩ : {x : F // x ∉ K.curve.range}) (K.bandPoint q₁ hq₁.ne') :=
    PathConnectedSpace.somePath _ _
  refine ⟨_, (v.map K.toCap.continuous).trans r₁.symm, a, ha,
    fun M hM => hMe M hM (v.map continuous_subtype_val), fun e' => ?_⟩
  obtain ⟨q₁', q₂', hq₁', hq₂', b', r', a', r₁', r₂', ha', hr₁', hr₂', hab', hMe'⟩ :=
    e'.exists_pieces
  let n₂ := K.bandSegment q₂ q₂' (mul_pos_of_neg_of_neg hq₂ hq₂')
  let n₁ := K.bandSegment q₁' q₁ (mul_pos hq₁' hq₁)
  let L := ((((v.trans b).trans n₂).trans b'.symm).trans n₁).trans v.symm
  let j : Path (K.cap.band q₁) (K.cap.band q₁') := (Path.segment q₁ q₁').map hband
  have hj₂ : arrow (n₂.map continuous_subtype_val) =
      arrow (r.map hband) ≫ arrow j ≫ inv (arrow (r'.map hband)) := by
    have h := arrow_eq ((SimplyConnectedSpace.paths_homotopic (Path.segment q₂ q₂')
      (r.trans ((Path.segment q₁ q₁').trans r'.symm))).map ⟨K.cap.band, hband⟩)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, arrow_trans, arrow_trans, arrow_symm] at h
    exact h
  have hj₁ : arrow (n₁.map continuous_subtype_val) = inv (arrow j) := by
    have h : j.symm = (Path.segment q₁' q₁).map hband := by
      rw [Path.map_symm, Path.segment_symm]
    rw [← arrow_symm, h]
    rfl
  have hL := arrow_map_closing continuous_subtype_val v b n₂ b' n₁
  rw [hj₁, hj₂] at hL
  have e₁ := K.cap.isLocalDiffeomorph_disc₁.isLocalHomeomorph.isOpenEmbedding_of_injective
    K.cap.injective_disc₁
  have e₂ := K.cap.isLocalDiffeomorph_disc₂.isLocalHomeomorph.isOpenEmbedding_of_injective
    K.cap.injective_disc₂
  have hn₁ : arrow (n₁.map K.toCap.continuous) = inv (arrow r₁') ≫ arrow r₁ := by
    rw [← arrow_symm, ← arrow_trans]
    exact arrow_eq (homotopic_of_mem_range e₁.isEmbedding _ _
      (fun t => ⟨_, (K.cap.toFun_band_pos _ (segment_snd_pos hq₁' hq₁ t)).symm⟩)
      (trans_mem (fun t => hr₁' _) hr₁))
  have hn₂ : arrow (n₂.map K.toCap.continuous) = arrow r₂ ≫ inv (arrow r₂') := by
    rw [← arrow_symm, ← arrow_trans]
    exact arrow_eq (homotopic_of_mem_range e₂.isEmbedding _ _
      (fun t => ⟨_, (K.cap.toFun_band_neg _ (segment_snd_neg hq₂ hq₂' t)).symm⟩)
      (trans_mem hr₂ fun t => hr₂' _))
  have hN := arrow_map_closing K.toCap.continuous v b n₂ b' n₁
  rw [hn₁, hn₂] at hN
  refine ⟨_, a', L.map continuous_subtype_val, L.map K.toCap.continuous, ha',
    fun M hM => hMe' M hM ((v.map continuous_subtype_val).trans j), fun t => (L t).2, fun t => rfl,
    (hL.trans (arrow_tied_comp_inv (v.map continuous_subtype_val) _ _ j _
      (r'.map hband)).symm).symm, Path.Homotopic.Quotient.eq.1 (hN.trans ?_)⟩
  change _ = arrow (((((v.map K.toCap.continuous).trans r₁.symm).trans a).trans a'.symm).trans
    ((v.map K.toCap.continuous).trans r₁.symm).symm)
  simp only [arrow_trans, arrow_symm, arrow_eq hab, arrow_eq hab']
  simp

/-- **The closed curve of two dual circles that bound discs dies after surgery.** -/
theorem Cut.Adds.near {N : Body K.base} {M : Body F} (hM : M.Normal)
    (h : K.Adds N K.curve K.curve.range M) {e e' : K.Dual} (he : M.Bounds e.curve)
    (he' : M.Bounds e'.curve) : e.Near N e' := by
  obtain ⟨x, u, a, ha, hx, hall⟩ := e.exists_tied
  obtain ⟨x', a', p, q, ha', hx', hp, hq, hxp, hqa⟩ := hall e'
  refine ⟨u, a, a', ha, ha', ?_⟩
  rw [← Path.Homotopic.Quotient.eq.2 hqa, ← h.mem_iff p q hp hq, ← hxp]
  exact M.mul_mem (M.inv_mem ((hx' M hM).1 he')) ((hx M hM).1 he)

end FurtherProofs.FloerNaturality

end
