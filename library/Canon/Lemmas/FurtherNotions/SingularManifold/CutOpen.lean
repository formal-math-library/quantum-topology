import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.FurtherNotions.SingularManifold.Double
import Canon.Lemmas.FurtherNotions.SingularManifold.Tangent

/-!
# The cut-open stratum

The double of a manifold with commuting collars is a bordism without ends, and a structure on the
tangent vectors that does not change along the collars gives a structure on its part in the orthant:
the stratum of a bordism with corners.
-/

open Set Function Filter Topology HigherBord Bundle

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {d n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  [IsManifold (𝓡 d) ∞ S]
  {ι : Type*} [Finite ι] {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S}

namespace IsProfile

variable {r : ℕ} {pos : ι → Fin r} {Φ : S → Fin r → ℝ} (P : IsProfile d a h σ pos Φ)
  (H : IsCollared d a h σ)

/-- The double at the times `1/2`. -/
def timedDouble (n : ℕ) (a : ℝ) (pos : ι → Fin r) (Φ : S → Fin r → ℝ) :
    Set ((Fin r → ℝ) × (Fin n → ℝ)) :=
  {y | y.1 ∈ doubleOf a pos Φ ∧ y.2 = fun _ => 1 / 2}

include P H

/-- Near each of its points the double has a local equation whose kernel, in the orthant, is the
image of the tangent space. -/
theorem exists_isLocalEquation {x : S} {z : Fin r → ℝ} (hz : IsOver a pos (Φ x) z) :
    ∃ (c : ℕ) (F : (Fin r → ℝ) × (Fin n → ℝ) → Fin c → ℝ),
      c + d = Module.finrank ℝ ((Fin r → ℝ) × (Fin n → ℝ)) ∧
      IsLocalEquation (timedDouble n a pos Φ) (z, fun _ => 1 / 2) F ∧
      ((∀ i, 0 ≤ z (pos i)) → ∀ v, fderiv ℝ F (z, fun _ => 1 / 2) v = 0 ↔
        v.2 = 0 ∧ ∃ u : TangentSpace (𝓡 d) x, mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u = v.1) := by
  obtain ⟨ε, c, hε, hε1, hA, h1, h2⟩ := P.exists_param H hz
  -- the parametrisation
  let L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun p => ε p • ContinuousLinearMap.proj p).prod 0
  let A : (Fin r → ℝ) → (Fin r → ℝ) × (Fin n → ℝ) := fun w => L w + (c, fun _ => 1 / 2)
  have hAw : ∀ w, A w = (fun p => ε p * w p + c p, fun _ => 1 / 2) := fun w =>
    Prod.ext (funext fun p => by simp [A, L]) (funext fun p => by simp [A, L])
  have hAd : ∀ w, HasFDerivAt A L w := fun w => L.hasFDerivAt.add_const _
  have hAs : ContDiff ℝ ∞ A := L.contDiff.add contDiff_const
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (A ∘ Φ) :=
    hAs.contMDiff.comp P.smooth
  have hd : ∀ u : TangentSpace (𝓡 d) x,
      mfderiv (𝓡 d) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (A ∘ Φ) x u =
        L (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u) := by
    intro u
    refine (mfderiv_comp_apply x (hAs.contMDiff.mdifferentiableAt (by simp))
      ((P.smooth x).mdifferentiableAt (by simp)) u).trans ?_
    rw [mfderiv_eq_fderiv, (hAd _).fderiv]
    rfl
  have hAx : (A ∘ Φ) x = (z, fun _ => 1 / 2) := by
    rw [comp_apply, hAw, hA]
  obtain ⟨c', F, hc, hF, hker⟩ := exists_isLocalEquation_of_param hΨ (x := x)
    (N := timedDouble n a pos Φ) (fun u v huv => P.immersive x (by
      rw [hd, hd] at huv
      funext p
      have h3 := congrFun (congrArg Prod.fst huv) p
      have h4 : ε p * mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u p =
        ε p * mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x v p := h3
      exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hε p) h4)) (by
    filter_upwards [h1] with y hy
    rw [comp_apply, hAw]
    exact ⟨⟨y, hy⟩, rfl⟩) (by
    intro W hW
    rw [hAx]
    filter_upwards [continuous_fst.continuousAt.eventually (h2 W hW)] with z' hz' hD
    obtain ⟨y, hyW, hy⟩ := hz' hD.1
    exact ⟨y, hyW, by rw [comp_apply, hAw, hy, ← hD.2]⟩)
  rw [hAx] at hF hker
  rw [finrank_euclideanSpace_fin] at hc
  refine ⟨c', F, hc, hF, fun hpos v => (hker v).trans ?_⟩
  have hL : ∀ w, L w = (w, 0) := fun w => Prod.ext (funext fun p => by
    have : ε p = 1 := hε1 p fun ⟨i, hi⟩ => hi ▸ hpos i
    simp [L, this]) rfl
  constructor
  · rintro ⟨u, hu⟩
    have h3 : v = (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u, 0) := hu.symm.trans ((hd u).trans (hL _))
    exact ⟨congrArg Prod.snd h3, u, (congrArg Prod.fst h3).symm⟩
  · rintro ⟨h3, u, hu⟩
    exact ⟨u, (hd u).trans ((hL _).trans (Prod.ext hu h3.symm))⟩

omit [IsManifold (𝓡 d) ∞ S] [Finite ι] in
/-- The double is bounded. -/
theorem isBounded_doubleOf : Bornology.IsBounded (doubleOf a pos Φ) := by
  obtain ⟨R, hR⟩ := P.isBounded.exists_norm_le
  refine (isBounded_iff_forall_norm_le).2 ⟨max R a, ?_⟩
  rintro z ⟨x, h1, h2⟩
  have h0 : ∀ p, |Φ x p| ≤ R := fun p => (norm_le_pi_norm (Φ x) p).trans (hR _ ⟨x, rfl⟩)
  refine (pi_norm_le_iff_of_nonneg (H.pos.le.trans (le_max_right _ _))).2 fun p => ?_
  by_cases hp : p ∈ range pos
  · obtain ⟨i, rfl⟩ := hp
    rcases h1 i with h3 | h3
    · exact (h3.le.trans (le_abs_self _)).trans ((h0 _).trans (le_max_left _ _))
    · exact h3.1.le.trans (le_max_right _ _)
  · rw [h2 p hp]
    exact (h0 p).trans (le_max_left _ _)

/-- The double is an embedded bordism. -/
theorem exists_pBordSimplex (n : ℕ) : ∃ τ : PBordSimplex r d n (fun _ => 1) 0,
    τ.I = (fun _ => endIntervals 1) ∧ τ.M = {x | (x.1, x.2.1) ∈ timedDouble n a pos Φ} := by
  have hclosed : IsClosed (timedDouble n a pos Φ) :=
    ((P.isClosed_doubleOf H).preimage continuous_fst).inter
      (isClosed_eq continuous_snd continuous_const)
  refine PBordSimplex.exists_of_isSubmanifold (fun _ => endIntervals 1) (timedDouble n a pos Φ)
    (fun y hy i => ?_) ?_ (fun y hy _ => hclosed.closure_eq ▸ hy) (fun y hy => ?_)
    fun i t y hy h1 h2 => ?_
  · rw [hy.2]
    simp only [endIntervals]
    norm_num
  · refine (P.isBounded_doubleOf H).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy.1
  · obtain ⟨y, τ⟩ := y
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy
    obtain ⟨c, F, hc, hF, -⟩ := P.exists_isLocalEquation H (n := n) hx
    exact ⟨c, F, hc, hF⟩
  · exfalso
    rw [hy.2] at h1 h2
    simp only [endIntervals] at h1 h2
    split_ifs at h1 h2 <;> linarith

omit P H in
/-- The graph of a structure on a stratum, the small radial coordinates set free. -/
def graphOf (n : ℕ) {B : Type} {E : B → Type} (a : ℝ) (pos : ι → Fin r) (Φ : S → Fin r → ℝ)
    (F : TangentBundle (𝓡 d) S → TotalSpace (EuclideanSpace ℝ (Fin d)) E) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) E n 0) :=
  {g | ∃ (q : TangentBundle (𝓡 d) S) (z : Fin r → ℝ), IsOver a pos (Φ q.1) z ∧
    (∀ i, 0 ≤ z (pos i)) ∧ g = (((extendZero r z, (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      (extendZero r (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ q.1 q.2), 0)), F q)}

/-- The images of the tangent spaces at points on one collar line agree. -/
theorem exists_mfderiv_eq {x y : S} {z : Fin r → ℝ} (hx : IsOver a pos (Φ x) z)
    (hy : IsOver a pos (Φ y) z) (hz : ∀ i, 0 ≤ z (pos i)) (u : TangentSpace (𝓡 d) x) :
    ∃ v : TangentSpace (𝓡 d) y, (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ y v : Fin r → ℝ) =
      mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u := by
  obtain ⟨c, F, -, hF, h1⟩ := P.exists_isLocalEquation H (n := 0) hx
  obtain ⟨c', F', -, hF', h2⟩ := P.exists_isLocalEquation H (n := 0) hy
  have hm : (z, fun _ => 1 / 2) ∈ timedDouble 0 a pos Φ := ⟨⟨x, hx⟩, rfl⟩
  have h3 := (tangentSpace_eq_ker hF hm).symm.trans (tangentSpace_eq_ker hF' hm)
  have h4 := (SetLike.ext_iff.1 h3 (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u, 0)).1
    ((h1 hz _).2 ⟨rfl, u, rfl⟩)
  exact ((h2 hz _).1 h4).2

/-- A structure that does not change along the collars takes one value for one vector. -/
theorem apply_eq {B : Type} {E : B → Type}
    {F : TangentBundle (𝓡 d) S → TotalSpace (EuclideanSpace ℝ (Fin d)) E}
    (hF : ∀ i x s, h i x < a → 0 < s → s < a → ∀ (u : TangentSpace (𝓡 d) x)
      (v : TangentSpace (𝓡 d) (σ i (s, x))), (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ _ v : Fin r → ℝ) =
        mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u → F ⟨σ i (s, x), v⟩ = F ⟨x, u⟩)
    (J : Finset ι) {x y : S} (hJ : ∀ i ∈ J, h i x < a ∧ h i y < a)
    (hxy : ∀ p, (∀ i ∈ J, p ≠ pos i) → Φ x p = Φ y p)
    {u : TangentSpace (𝓡 d) x} {v : TangentSpace (𝓡 d) y}
    (huv : (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u : Fin r → ℝ) =
      mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ y v) : F ⟨x, u⟩ = F ⟨y, v⟩ := by
  classical
  induction J using Finset.induction_on generalizing x with
  | empty =>
    obtain rfl := P.injective (funext fun p => hxy p (by simp))
    rw [P.immersive x huv]
  | insert i J hi ih =>
    obtain ⟨h1, h2⟩ := hJ i (Finset.mem_insert_self i J)
    have h4 : h i x < 4 * a := by linarith [H.pos]
    have h5 : h i y < 4 * a := by linarith [H.pos]
    have h0 := H.height_pos i y
    have hpos : Φ (σ i (h i y, x)) (pos i) = Φ y (pos i) := by
      rw [P.apply_pos, P.apply_pos, H.height_slide i x _ h4 h0 h5]
    have hne : ∀ p, p ≠ pos i → Φ (σ i (h i y, x)) p = Φ x p :=
      P.apply_slide i x _ h1.le h0 h2.le
    have hΦy : ∀ i, 0 ≤ Φ x (pos i) := fun i => (P.pos_apply H i x).le
    obtain ⟨w, hw⟩ := P.exists_mfderiv_eq H (x := x) (y := σ i (h i y, x)) (z := Φ x)
      ⟨fun i' => Or.inl (abs_of_nonneg (hΦy i')), fun _ _ => rfl⟩ ⟨fun i' => by
        by_cases e : i' = i
        · subst e
          refine Or.inr ⟨?_, ?_⟩
          · rw [abs_of_nonneg (hΦy _)]
            exact (P.apply_lt_iff H).2 h1
          · rw [hpos]
            exact (P.apply_lt_iff H).2 h2
        · refine Or.inl ?_
          rw [abs_of_nonneg (hΦy _), hne _ fun h => e (P.injective_pos h)],
        fun p hp => (hne p fun e => hp ⟨i, e.symm⟩).symm⟩ hΦy u
    rw [← hF i x _ h1 h0 h2 u w hw]
    refine ih (fun i' hi' => ?_) (fun p hp => ?_) (hw.trans huv)
    · rw [H.height_slide_of_ne i i' x _ (fun e => hi (e ▸ hi')) h4 h0 h5]
      exact hJ i' (Finset.mem_insert_of_mem hi')
    · by_cases e : p = pos i
      · rw [e, hpos]
      · rw [hne p e]
        refine hxy p fun i' hi' => ?_
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact e
        · exact hp i' hi'

end IsProfile

/-- **The cut-open stratum.**  A structure on the stratum that does not change along the collars
gives one on the part of the double in the orthant. -/
theorem exists_isBundleGraph {m : ℕ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - m))) S] [IsManifold (𝓡 (n - m)) ∞ S]
    {h : ι → S → ℝ} {σ : ι → ℝ × S → S} {r : ℕ} {pos : ι → Fin r} {Φ : S → Fin r → ℝ}
    (P : IsProfile (n - m) a h σ pos Φ) (H : IsCollared (n - m) a h σ) {c : ℕ}
    (hc : ∀ p : Fin r, p ∈ range pos ↔ (p : ℕ) < c) {B : Type} {E : B → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - m))) E)]
    {F : TangentBundle (𝓡 (n - m)) S → TotalSpace (EuclideanSpace ℝ (Fin (n - m))) E}
    (hFc : Continuous F)
    (hlin : ∀ x, ∃ (b : B) (e : TangentSpace (𝓡 (n - m)) x ≃ₗ[ℝ] E b), ∀ v, F ⟨x, v⟩ = ⟨b, e v⟩)
    (hF : ∀ i x s, h i x < a → 0 < s → s < a → ∀ (u : TangentSpace (𝓡 (n - m)) x)
      (v : TangentSpace (𝓡 (n - m)) (σ i (s, x))),
      (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ _ v : Fin r → ℝ) =
        mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ x u → F ⟨σ i (s, x), v⟩ = F ⟨x, u⟩) :
    ∃ τ : PBordSimplex r (n - m) n (fun _ => 1) 0, τ.I = (fun _ => endIntervals 1) ∧
      IsWallSymmetric τ.M c ∧ IsBundleGraph τ c (IsProfile.graphOf n a pos Φ F) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨τ, hI, hM⟩ := P.exists_pBordSimplex H n
  have hmem : ∀ x : Total r n 0, x ∈ τ.M ↔
      x.1 ∈ doubleOf a pos Φ ∧ x.2 = (fun _ => 1 / 2, ExtSimplex.vertex 0) := by
    intro x
    rw [hM]
    exact and_congr_right fun _ => ⟨fun h => Prod.ext h (ExtSimplex.eq_vertex_zero _),
      fun h => congrArg Prod.fst h⟩
  -- the tangent spaces in the orthant
  have hvert : ∀ (x : Total r n 0) (y : S), x ∈ τ.M → (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
      IsOver a pos (Φ y) x.1 → ∀ v, v ∈ verticalSpace τ.M x ↔ v.2 = 0 ∧
        ∃ u : TangentSpace (𝓡 (n - m)) y, mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ y u = v.1 := by
    intro x y hx hpos hy v
    obtain ⟨c', G, -, hG, hker⟩ := P.exists_isLocalEquation H (n := n) hy
    have h1 : (x.1, x.2.1) = (x.1, fun _ => 1 / 2) :=
      Prod.ext rfl (congrArg Prod.fst ((hmem x).1 hx).2)
    have h2 : (x.1, fun _ => 1 / 2) ∈ IsProfile.timedDouble n a pos Φ := ⟨⟨y, hy⟩, rfl⟩
    rw [τ.verticalSpace_eq_tangentSpace hM hx, h1, tangentSpace_eq_ker hG h2]
    exact hker (fun i => hpos _ ((hc _).1 ⟨i, rfl⟩)) v
  have hpick : ∀ q : cornerBundle τ.M c, ∃ w : TangentBundle (𝓡 (n - m)) S,
      IsOver a pos (Φ w.1) q.1.1.1 ∧
        (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ w.1 w.2 : Fin r → ℝ) = q.1.2.1 := by
    intro q
    obtain ⟨y, hy⟩ := ((hmem q.1.1).1 q.2.1.1).1
    obtain ⟨-, u, hu⟩ := (hvert q.1.1 y q.2.1.1 q.2.2 hy q.1.2).1 q.2.1.2
    exact ⟨⟨y, u⟩, hy, hu⟩
  choose pick hpick1 hpick2 using hpick
  -- any choice gives the same value
  have hval : ∀ (q : cornerBundle τ.M c) (w : TangentBundle (𝓡 (n - m)) S),
      IsOver a pos (Φ w.1) q.1.1.1 →
      (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ w.1 w.2 : Fin r → ℝ) = q.1.2.1 →
      F (pick q) = F w := by
    intro q w h1 h2
    have hlt : ∀ y, IsOver a pos (Φ y) q.1.1.1 → ∀ i, |q.1.1.1 (pos i)| < a → h i y < a := by
      intro y hy i hi
      refine (P.apply_lt_iff H).1 ?_
      rcases hy.1 i with h | h
      · rwa [← h]
      · exact h.2
    refine P.apply_eq H hF (Finset.univ.filter fun i => |q.1.1.1 (pos i)| < a) (fun i hi => ?_)
      (fun p hp => ?_) ((hpick2 q).trans h2.symm)
    · have hi' : |q.1.1.1 (pos i)| < a := (Finset.mem_filter.1 hi).2
      exact ⟨hlt _ (hpick1 q) i hi', hlt _ h1 i hi'⟩
    · by_cases hr : p ∈ range pos
      · obtain ⟨i, rfl⟩ := hr
        have hi : ¬ |q.1.1.1 (pos i)| < a := fun h =>
          hp i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) rfl
        rw [← ((hpick1 q).1 i).resolve_right fun h => hi h.1,
          ← (h1.1 i).resolve_right fun h => hi h.1]
      · rw [← (hpick1 q).2 p hr, ← h1.2 p hr]
  refine ⟨τ, hI, fun x hx p hp => ?_, F ∘ pick, ?_, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨⟨y, hy1, hy2⟩, hx2⟩ := (hmem x).1 hx
    refine (hmem _).2 ⟨⟨y, fun i => ?_, fun q hq => ?_⟩, hx2⟩
    · show |update x.1 p (-(x.1 p)) (pos i)| = _ ∨ |update x.1 p (-(x.1 p)) (pos i)| < a ∧ _
      have : |update x.1 p (-(x.1 p)) (pos i)| = |x.1 (pos i)| := by
        by_cases e : pos i = p
        · subst e
          rw [update_self, abs_neg]
        · rw [update_of_ne e]
      rw [this]
      exact hy1 i
    · show update x.1 p (-(x.1 p)) q = _
      rw [update_of_ne fun e : q = p => hq (by rw [e]; exact (hc p).2 hp)]
      exact hy2 q hq
  · -- continuity
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨ε, k, hε, -, -, h1, h2⟩ := P.exists_param H (hpick1 q₀)
    let Y : cornerBundle τ.M c → TangentBundle (𝓡 (n - m)) S := fun q =>
      if hq : ∃ w : TangentBundle (𝓡 (n - m)) S, (fun p => ε p * Φ w.1 p + k p) = q.1.1.1 ∧
        IsOver a pos (Φ w.1) q.1.1.1 ∧
        (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ w.1 w.2 : Fin r → ℝ) = q.1.2.1 then
      hq.choose else pick q₀
    have hz : Tendsto (fun q : cornerBundle τ.M c => q.1.1.1) (𝓝 q₀) (𝓝 q₀.1.1.1) :=
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    have hY : ∀ W ∈ 𝓝 (pick q₀).1, ∀ᶠ q in 𝓝 q₀, (Y q).1 ∈ W ∧ IsOver a pos (Φ (Y q).1) q.1.1.1 ∧
        (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ (Y q).1 (Y q).2 : Fin r → ℝ) = q.1.2.1 := by
      intro W hW
      filter_upwards [hz.eventually (h2 _ (inter_mem hW h1))] with q hq
      obtain ⟨y, ⟨hyW, hy1⟩, hy2⟩ := hq ((hmem q.1.1).1 q.2.1.1).1
      have hy3 : IsOver a pos (Φ y) q.1.1.1 := hy2 ▸ hy1
      obtain ⟨-, u, hu⟩ := (hvert q.1.1 y q.2.1.1 q.2.2 hy3 q.1.2).1 q.2.1.2
      have hex : ∃ w : TangentBundle (𝓡 (n - m)) S, (fun p => ε p * Φ w.1 p + k p) = q.1.1.1 ∧
          IsOver a pos (Φ w.1) q.1.1.1 ∧
          (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ w.1 w.2 : Fin r → ℝ) = q.1.2.1 :=
        ⟨⟨y, u⟩, hy2, hy3, hu⟩
      have hYq : Y q = hex.choose := dif_pos hex
      obtain ⟨h3, h4, h5⟩ := hex.choose_spec
      rw [← hYq] at h3 h4 h5
      refine ⟨?_, h4, h5⟩
      convert hyW
      refine P.injective (funext fun p => ?_)
      have h6 : ε p * Φ (Y q).1 p + k p = ε p * Φ y p + k p := congrFun (h3.trans hy2.symm) p
      exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hε p) (add_right_cancel h6)
    have hlim : Tendsto Y (𝓝 q₀) (𝓝 (pick q₀)) := by
      refine tendsto_of_tendsto_mfderiv (P.smooth.of_le (by simp)) (P.immersive _)
        (fun W hW => (hY W hW).mono fun q hq => hq.1) ?_
      rw [hpick2]
      have h3 : Tendsto (fun q : cornerBundle τ.M c => q.1.2.1) (𝓝 q₀) (𝓝 q₀.1.2.1) :=
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      exact h3.congr' ((hY univ univ_mem).mono fun q hq => hq.2.2.symm)
    exact ((hFc.tendsto _).comp hlim).congr'
      ((hY univ univ_mem).mono fun q hq => (hval q _ hq.2.1 hq.2.2).symm)
  · -- linearity
    obtain ⟨y, hy⟩ := ((hmem x).1 hx).1
    obtain ⟨b, e, he⟩ := hlin y
    let D : TangentSpace (𝓡 (n - m)) y →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
      (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ y).toLinearMap.prod 0
    have hD : ∀ u, D u ∈ verticalSpace τ.M x := fun u =>
      (hvert x y hx hpos hy _).2 ⟨rfl, u, rfl⟩
    let L : TangentSpace (𝓡 (n - m)) y ≃ₗ[ℝ] verticalSpace τ.M x :=
      LinearEquiv.ofBijective (D.codRestrict _ hD) ⟨fun u v huv =>
        P.immersive y (congrArg (fun w : verticalSpace τ.M x => w.1.1) huv), fun w => by
          obtain ⟨h1, u, hu⟩ := (hvert x y hx hpos hy _).1 w.2
          exact ⟨u, Subtype.ext (Prod.ext hu h1.symm)⟩⟩
    refine ⟨b, L.symm.trans e, fun q hq => ?_⟩
    subst hq
    have h1 : L (L.symm ⟨q.1.2, q.2.1.2⟩) = ⟨q.1.2, q.2.1.2⟩ := L.apply_symm_apply _
    have h2 := hval q ⟨y, L.symm ⟨q.1.2, q.2.1.2⟩⟩ hy
      (congrArg (fun w : verticalSpace τ.M q.1.1 => w.1.1) h1)
    exact h2.trans (he _)
  · ext g
    constructor
    · rintro ⟨w, z, hz1, hz2, rfl⟩
      have hx : ((z, (fun _ => 1 / 2, ExtSimplex.vertex 0)) : Total r n 0) ∈ τ.M :=
        (hmem _).2 ⟨⟨w.1, hz1⟩, rfl⟩
      have hpos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ z p := fun p hp => by
        obtain ⟨i, rfl⟩ := (hc p).2 hp
        exact hz2 i
      let q : cornerBundle τ.M c := ⟨((z, (fun _ => 1 / 2, ExtSimplex.vertex 0)),
        (mfderiv (𝓡 (n - m)) 𝓘(ℝ, Fin r → ℝ) Φ w.1 w.2, 0)),
        ⟨hx, (hvert _ w.1 hx hpos hz1 _).2 ⟨rfl, w.2, rfl⟩⟩, hpos⟩
      exact ⟨q, Prod.ext rfl (hval q w hz1 rfl)⟩
    · rintro ⟨q, rfl⟩
      have h1 := (hmem _).1 q.2.1.1
      refine ⟨pick q, q.1.1.1, hpick1 q, fun i => q.2.2 _ ((hc _).1 ⟨i, rfl⟩), ?_⟩
      obtain ⟨h2, -⟩ := (hvert _ _ q.2.1.1 q.2.2 (hpick1 q) _).1 q.2.1.2
      rw [hpick2]
      exact Prod.ext (Prod.ext (Prod.ext rfl h1.2) (Prod.ext rfl h2)) rfl

end CobordismSingularities
