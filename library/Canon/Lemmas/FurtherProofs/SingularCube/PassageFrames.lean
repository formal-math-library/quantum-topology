/-
The frames of the parts between the last links of a cube where no piece is changing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialPassage

/-!
# The frames of passages off the changes

The parts between the last links of a cube of resolutions are the orbifolds of the pairs of
vertices, with the official time.  Where no piece is changing, such a part is a cylinder over the
link of a vertex, so its frames are those which the official metric gives there.

## Main definition

* `FurtherProofs.SingularCube.changeSet`: the points at which a piece is changing.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isGivenOver_passage`
-/

open scoped Manifold ContDiff Topology MatrixOrder
open Set Manifold Metric SingularInstanton TranslationFamily

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The points of the slices are smooth functions of those over them. -/
private theorem contMDiff_homeo {N m : ℕ} {Z : SaddleCube N} (R : Z.Realization m)
    (v : Fin N → Fin 3) : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun z : Cover (𝓡 3) (R.slice v).Space => R.homeo v (proj z) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
  have h (i : Fin 4) : IsSmoothFunction (𝓡 3)
      ((fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) i) ∘ R.homeo v) :=
    R.isSmoothFunction_comp v ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp contMDiff_coe_sphere)
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.2 h)).codRestrict_sphere _

/-- The given frames of a cylinder. -/
private theorem isGivenOver_cylinder {K : FloerSlice} {A : S3 → Matrix (Fin 3) (Fin 3) ℝ}
    {c : K.Space → S3} {O : Set K.Space} (h : K.frame.IsGivenOver sphereFrame A c O)
    (hc : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z : Cover (𝓡 3) K.Space => c (proj z)) :
    K.frame.cylinder.IsGivenOver sphereFrame.cylinder (fun q => productGram (A q.2))
      (Prod.map id c) (univ ×ˢ O) := fun y hy hO => by
  refine (InstantonKnot.MetricFrame.derivMatrix_prodMap K.frame.cover sphereFrame (p := y)
    (hc.mdifferentiable (by simp) y.2)).trans ?_
  ext i l
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
  · rfl
  · rfl
  · rfl
  · exact congrFun (congrFun (h y.2 hy.2 hO.2) i) l

/-- The given frames of an orbifold which is a cylinder for a time. -/
private theorem isGivenOver_of_cylinder {K : FloerSlice} {A : S3 → Matrix (Fin 3) (Fin 3) ℝ}
    {c : K.Space → S3} {O : Set K.Space} (h : K.frame.IsGivenOver sphereFrame A c O)
    (hc : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z : Cover (𝓡 3) K.Space => c (proj z)) {M : Type}
    [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {e : OpenPartialHomeomorph (ℝ × K.Space) M}
    (he : K.frame.cylinder.IsIdentification T e) {U : Set M} (hU : IsOpen U) {ρ : M → ℝ × S3}
    {s : ℝ} (hρ : ∀ x ∈ e.target, x ∈ U → ρ x = ((e.symm x).1 + s, c (e.symm x).2)) :
    T.IsGivenOver sphereFrame.cylinder (fun q => productGram (A q.2)) ρ
      {x | x ∈ e.target ∧ x ∈ U ∧ (e.symm x).2 ∈ O} := fun y hy hO =>
  (isGivenOver_cylinder h hc).of_isIdentification
    (fun z _ => (contMDiff_id.prodMap hc).mdifferentiable (by simp) z)
    ((he.symm.restrOpen hU).trans (K.frame.isIdentification_translate s))
    (fun x hx => (hρ x hx.1.1 hx.1.2).symm) y hy ⟨⟨⟨hO.1, hO.2.1⟩, trivial⟩, trivial, hO.2.2⟩

variable {P : Diagram.PD} {o : P.Orientation}

/-- The points at which a piece is changing. -/
def changeSet (Z : SaddleCube P.numCrossings) : Set (ℝ × S3) :=
  ⋃ i, Icc (eventTime i (0 : Fin 5)) (eventTime i (0 : Fin 5) + 1) ×ˢ (Z.ball i '' closedBall 0 1)

namespace SaddleCube.Realization.HasMetrics

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {τ : parameterSpace (differing v u)} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ (pieceTimes huv.le τ)) Q)

include h in
/-- Where the balls show the pictures of a vertex, the official metric is the product with that of
this vertex. -/
private theorem orthonormalMatrix_pair {w : P.Crossing → Fin 2} (huw : u ≤ w) (hwv : w ≤ v)
    {x : ℝ × S3} (hw : x ∈ stillRegion Z.ball (embed (raise _ w))) {τ : P.Crossing → ℝ} {t : ℝ}
    (ht : ∀ i ∈ differing v u, x.2 ∈ Z.ball i '' closedBall 0 1 →
      (x.1 < eventTime i (0 : Fin 5) → t < τ i) ∧
        (eventTime i (0 : Fin 5) + 1 < x.1 → τ i + 1 < t))
    (hx : toQuaternion (Ψ x).2 ∈ pairSlices X huv τ t) :
    toQuaternion (Ψ x).2 ∈ (X.ball w).arcLink.complement ∧
      orthonormalMatrix (pairMetrics X huv τ t (toQuaternion (Ψ x).2)) =
        productGram (CFC.sqrt ((X.aux w).metric (toQuaternion (Ψ x).2))⁻¹) := by
  obtain ⟨ε, hε, hP⟩ := exists_isProduct_pair X
  obtain ⟨h1, h2⟩ := hP huv τ w t (toQuaternion (Ψ x).2) fun i hi => by
    have h3 := (h.mem_ball_iff x i).1
      (image_mono ball_subset_closedBall (h.isCubeOfData.mem_ball hi))
    refine ⟨fun h4 => (hwv i).antisymm (h4 ▸ huw i), fun h4 => ?_⟩
    have h5 := ht i (by simpa [differing] using h4) h3
    have h6 := hw i h3 0
    refine ⟨fun h7 => (h5.1 (h6.2 ?_)).trans_le (le_add_of_nonneg_right hε.le), fun h7 =>
      (sub_lt_self _ hε).trans (h5.2 (h6.1 ?_))⟩
    · exact Fin.le_def.2 (show 1 ≤ (w i : ℕ) from (congrArg Fin.val h7).ge)
    · exact Fin.le_def.2 (show (w i : ℕ) ≤ 0 from (congrArg Fin.val h7).le)
  have h3 : ¬ ∃ i θ, toQuaternion (Ψ x).2 = toQuaternion ((X.ball w).arcLink.link i θ) :=
    mt h1.2 hx.2.1
  refine ⟨⟨hx.1, not_or.2 ⟨h3, fun h4 => hx.2.2 ?_⟩⟩, ?_⟩
  · rw [X.sheet_eq]
    refine h4.imp fun s h4 => ⟨h4.1, h4.2.trans (congrArg _ ?_)⟩
    exact congrArg (fun f => (f (ballDisk s) : EuclideanSpace ℝ (Fin 4))) (X.ball_eq w u)
  · rw [h2 hx.1 h3, orthonormalMatrix_productGram]

include h in
/-- Where the balls show the pictures of a vertex, the frames of an orbifold which is a cylinder
over its link are those of its metric. -/
private theorem isGivenOver_of_isIdentification {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {w : P.Crossing → Fin 2} {a : Fin P.numCrossings → Fin 6} (ha : a = embed (raise _ w))
    {e : OpenPartialHomeomorph (ℝ × (R.slice (pictures a)).Space) M}
    (hei : (R.slice (pictures a)).frame.cylinder.IsIdentification T e) {q : M → ℝ × S3}
    (hq : Continuous q) {t : ℝ × S3 → ℝ} {c : ℝ}
    (he : ∀ y ∈ e.target, e.symm y = (t (q y), (R.homeo _).symm (q y).2)) :
    T.IsGivenOver sphereFrame.cylinder
      (fun y => productGram (CFC.sqrt ((X.aux w).metric (toQuaternion y.2))⁻¹))
      (fun x => (t (q x) - c + ((Ψ (q x)).1 - (q x).1), (Ψ (q x)).2))
      {x | x ∈ e.target ∧ q x ∈ stillRegion Z.ball a ∧
        toQuaternion (Ψ (q x)).2 ∈ (X.ball w).arcLink.complement} := by
  have h1 {b : Fin P.numCrossings → Fin 3} (hb : b = raise _ w) :
      (R.slice b).frame.IsGivenOver sphereFrame
        (fun y => CFC.sqrt ((X.aux w).metric (toQuaternion y))⁻¹) (χ w ∘ R.homeo b)
        {x | toQuaternion (χ w (R.homeo b x)) ∈ (X.ball w).arcLink.complement} := by
    subst hb
    exact h.isGivenOver_slice w
  have h2 (x : M) (hx : x ∈ e.target) (hxa : q x ∈ stillRegion Z.ball a) :
      (t (q x) - c + ((Ψ (q x)).1 - (q x).1), (Ψ (q x)).2) =
        ((e.symm x).1 + -c, χ w (R.homeo _ (e.symm x).2)) := by
    rw [he x hx, h.apply_of_mem_stillRegion w (ha ▸ hxa), sub_self, add_zero, sub_eq_add_neg,
      Homeomorph.apply_symm_apply]
  have h3 := isGivenOver_of_cylinder (h1 ((congrArg pictures ha).trans (pictures_embed _)))
    ((χ w).contMDiff.comp (contMDiff_homeo R _)) hei
    ((isOpen_stillRegion Z.isSaddleCube a).preimage hq) h2
  exact fun y hy hO => h3 y hy ⟨hO.1, hO.2.1, (congrArg (fun z : ℝ × S3 => toQuaternion z.2 ∈
    (X.ball w).arcLink.complement) (h2 _ hO.1 hO.2.1)).mp hO.2.2⟩

include h hβ hG hr hf hK hKm huv hQ

/-- **Off the changes the frames of a passage are those of the official metric**, with the official
time. -/
theorem isGivenOver_passage :
    (p.frame.stretch Q).IsGivenOver sphereFrame.cylinder
      (fun q => orthonormalMatrix (pairMetrics X huv τ q.1 (toQuaternion q.2)))
      (fun x => (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1,
        (Ψ x.1).2))
      {x | x.1 ∉ changeSet Z ∧ toQuaternion (Ψ x.1).2 ∈ pairSlices X huv τ
        (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1)} := by
  intro y hy hO
  have h1 := exists_change_or_exists_cylinder hβ hG hr hf hK (embed_raise_lt.2 huv) hQ hKm (proj y)
  rcases h1 with ⟨i, hi, ht, -⟩ | ⟨w, huw, hwv, hw, e, hxe, he, hei⟩
  · exact (hO.1 (mem_iUnion.2 ⟨i, ht, hi⟩)).elim
  let x : ℝ × S3 := (proj y : p.part).1
  let z (i : P.Crossing) : Fin 2 := ⟨w.1 i, Nat.lt_succ_of_le (w.2 i)⟩
  have hz : w.1 = embed (raise _ z) := funext fun i => Fin.ext rfl
  have h1 : x ∈ stillRegion Z.ball (embed (raise _ z)) := hz ▸ hw
  have h2 (i : P.Crossing) (hi : i ∈ differing v u) (hx : x.2 ∈ Z.ball i '' closedBall 0 1) :=
    h.officialTime_lt_and_lt hβ hG hr hf hK huv hQ (l := pieceTimes huv.le τ) hx
      (by simpa [differing] using hi)
  have h3 := h.orthonormalMatrix_pair huv huw hwv h1 (τ := τ.1) h2 hO.2
  have h4 := h.isGivenOver_of_isIdentification hz hei.toIsIdentification
    (q := fun x : p.part => (x.1 : ℝ × S3)) continuous_subtype_val
    (t := passageTime β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ))
    (c := softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-(pieceTimes huv.le τ).1)) he
  exact (h4 y hy ⟨hxe, hw, h3.1⟩).trans h3.2.symm

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
