/-
The perturbations of the official equations between two vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.StaticSlabs
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSlices
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem
import Canon.Lemmas.FurtherProofs.SingularCube.PassageFrames
import Canon.Lemmas.FurtherProofs.SingularCube.StaticParts
import Canon.Lemmas.FurtherProofs.SingularCube.StillPassages

/-!
# The perturbations of the official families

Between the links of two vertices of a cube of resolutions there are the changes at which both
differ, and for each choice of their times this part is the official orbifold.  The equations have
perturbations near the links of the vertices in between.  There the orbifold is a cylinder, and the
perturbations are those by which the cube of resolutions is defined.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isStaticTerm_time`: **the
  perturbations** near each official time.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Metric SingularInstanton TranslationFamily
open FurtherProofs.InstantonKnot (Slab formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private local instance : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  inferInstance

/-- The last links are those of the vertices. -/
private theorem exists_embed {N : ℕ} {p : lastLinks N 5 → Prop} (h : ∃ s, p s) :
    ∃ a ha, p ⟨embed (raise N a), ha⟩ := by
  obtain ⟨s, h⟩ := h
  obtain ⟨a, rfl⟩ := exists_lastLink_eq s
  exact ⟨a, (lastLink a).2, h⟩

/-- Where the balls show the pictures of a link, nothing changes. -/
private theorem notMem_changeSet {P : Diagram.PD} {Z : SaddleCube P.numCrossings}
    {v : Fin P.numCrossings → Fin 6} {x : ℝ × S3} (hx : x ∈ stillRegion Z.ball v) :
    x ∉ changeSet Z := by
  rw [changeSet, mem_iUnion]
  rintro ⟨i, h1, h2⟩
  obtain ⟨h3, h4⟩ := hx i h2 0
  rcases le_or_gt (v i) (Fin.castSucc 0) with h5 | h5
  · exact (h3 h5).not_ge h1.2
  · exact (h4 (Fin.castSucc_lt_iff_succ_le.1 h5)).not_ge h1.1

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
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
  {τ : parameterSpace (differing v u)}
  -- the family over the passage
  {Q : Family p.bundle (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  (hQ : ∀ l, p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) (Q.metric l))
  -- the official orbifold
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
  {T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T₁}
  {j : p.part ≃ₜ ConeManifold D}
  (hjΨ : ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
    (pieceTimes huv.le τ) x.1, (Ψ x.1).2))
  -- the official family
  {Q' : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]}
  -- the slices of the vertices and their perturbations
  {S : ∀ v : P.Crossing → Fin 2, VertexSlice X (R.vertex (raise _ v)) v}
  {k : ∀ v : P.Crossing → Fin 2, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
  (hS : ∀ v, (S v).IsLiftedBy w f₁ (R.homeo _) (χ v) (k v))
  {V : ∀ v : lastLinks P.numCrossings 5, TermSpace (R.slice (pictures v.1)).datum}
  {Φ : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
  (hV : ∀ v hv, (S v).HasTerms (V ⟨embed (raise _ v), hv⟩) (Φ v) (C v))
  {d : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairTerm P.numCrossings} {T T' : ℝ}
  (hd : ∀ v u, u < v → (d v u).IsFor T' v u) (hT : 4 * (r + 5) + 2 ≤ T)
  (hQd : p.HasCubeTerms
    (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) T V d Q)
  -- the isomorphism of the bundles
  {U U' : p.part → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : p.part → Matrix (Fin 4) (Fin 4) ℝ}
  {b : p.part → FormSpace} (hU : (p.bundle.stretch (Q.metric (pieceTimes huv.le τ))).IsBundleMap F
    j.toOpenPartialHomeomorph U B b) (hUU : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) U U' univ)
  (hB : ∀ x : p.part, x.1 ∉ changeSet Z → B x = 1)
  (hUn : ∀ (a : P.Crossing → Fin 2) (J : Set ℝ),
    (∀ x : p.part, (j x : ℝ × S3).1 ∈ J → x.1 ∈ stillRegion Z.ball (embed (raise _ a))) →
    ∃ n : ℝ × (R.vertex (raise _ a)).Space → ℍ[ℝ],
      ContinuousOn n (J ×ˢ {y | (S a).point y ∈ (X.ball a).arcLink.complement}) ∧
      ∀ x : p.part, ∀ t ∈ J, ∀ y, (S a).point y ∈ (X.ball a).arcLink.complement →
        j x = (t, χ a (R.homeo _ y)) → ‖n (t, y)‖ = 1 ∧ ∀ q,
          U' x (((S a).turn y).symm q) = n (t, y) * q * (n (t, y))⁻¹)
  (hQt : ∀ l A, F.IsConnection A → ∀ x, (Q.rebase (pieceTimes huv.le τ)).term l (fun y =>
      formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y)) + b y) x =
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q'.term l A (j x)))
include h hβ hG hr hf hK hKm hQ hjΨ hS hV hd hT hQd hU hUU hB hUn hQt

/-- **The official perturbations** are those of the links in between. -/
theorem isStaticTerm_time (t₀ : ℝ) :
    ((∀ᶠ z : parameterSpace (differing v u) × ℝ in 𝓝 (τ, t₀), ∀ B k, ∀ x ∈ pairSlices X huv z.1 z.2,
      staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
        (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u) z.1 z.2 B k x =
          0) ∧
      ∀ᶠ z : Times (changes (embed (raise _ v)) (embed (raise _ u))) × ℝ in
        𝓝 (pieceTimes huv.le τ, t₀), ∀ a, F.IsConnection a → ∀ x : ConeManifold D,
          (x : ℝ × S3).1 = z.2 → Q'.term z.1 a x = 0) ∨
    ∃ (N : SliceDatum (𝓡 3)) (V : Set ℍ[ℝ]) (g₁ : Gram) (A₀ : Form) (m : Gram) (ρ : N.Slice → ℍ[ℝ])
      (c : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)) (u₁ : ℝ × N.Slice → ℍ[ℝ])
      (U₁ : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b₁ : ℝ × N.Slice → FormSpace)
      (f₂ : parameterSpace (differing v u) × ℝ → Form → ℝ)
      (Y : parameterSpace (differing v u) × ℝ → SliceTerm N.bundle),
      IsStaticSlab F (fun q : ConeManifold D => (q.1, toQuaternion q.2)) t₀ N V g₁ A₀ m ρ c u₁ U₁
          b₁ ∧
        IsStaticTerm (pairSlices X huv)
          (staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric)
            v u (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u))
          τ (pieceTimes huv.le) Q'
          (fun l q => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l (j.symm q).1)
          t₀ V g₁ A₀ m ρ c U₁ b₁ f₂ Y := by
  have hstill (a : P.Crossing → Fin 2) {x : ℝ × S3} {b : ℝ} (hb : |b| < r + 4)
      (hx : x.1 = (R.withSteps hs).graph (embed (raise _ a)) x.2 + 1 / (4 * (r + 4)) * b) :
      x ∈ stillRegion Z.ball (embed (raise _ a)) := by
    refine (R.withSteps hs).mem_stillRegion _ _ ?_
    rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity), one_div,
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have key := hK.terms_eq_zero_or_exists hr hf (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) (embed_raise_lt.2 huv)
    p hT (fun s w _ hws _ => hd s w hws) hQ hQd
    (θ := fun l (x : ℝ × S3) => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x)
    (fun l s _ _ x hx => by
      obtain ⟨a, rfl⟩ := exists_lastLink_eq s
      refine h.officialTime_eq (w := a) (hstill a hx ?_) l
      rw [congrFun (hK.place_eq _) x]
      change x.1 = (R.withSteps hs).graph (embed (raise _ a)) x.2 +
        _ * (4 * (r + 4) * (x.1 - (R.withSteps hs).graph (embed (raise _ a)) x.2))
      field_simp
      ring) (pieceTimes huv.le τ) t₀
  have hres (a : P.Crossing → Fin 2) : resolution (embed (raise _ a)) = a := resolution_lastLink a
  simp only [hres] at key
  rcases key with ⟨h1, h2⟩ | key
  · refine .inl (eventually_eq_zero huv hU hQt (θ := fun l (x : p.part) =>
      officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1)
      (fun x => congrArg Prod.fst (hjΨ x).symm) h1 ?_)
    filter_upwards [h2] with z hz A hA x hx
    have h3 : p.bundle.IsConnection
        ((Q.metric (pieceTimes huv.le τ)).inv.components A) := by
      rwa [← p.bundle.isConnection_components (Q.metric (pieceTimes huv.le τ)),
        (Q.metric _).components_components_inv]
    exact hz _ h3 x hx
  · have key := exists_embed key
    obtain ⟨a, ha', e, hus, hsv, hb, ha, he, hes, het, hQ'⟩ := key
    simp only [hres] at hus hsv hb ha hQ'
    refine .inr ?_
    -- the official times between the changes
    let J : Set ℝ := {t | (∀ i ∈ differing v a, τ.1 i + 1 < t) ∧ ∀ i ∈ differing a u, t < τ.1 i}
    have hJ : IsOpen J := by
      simp only [J, ofPred_and, ofPred_forall]
      exact (isOpen_biInter_finset fun _ _ => isOpen_Ioi).inter
        (isOpen_biInter_finset fun _ _ => isOpen_Iio)
    have ht₀ : t₀ ∈ J := ⟨hb, ha⟩
    have hn := hUn a J fun x hx => h.mem_stillRegion hβ hG hr hf hK huv (hQ _) hus hsv
      (fun i hi => (hx.1 i hi).trans_eq (congrArg Prod.fst (hjΨ x)))
      fun i hi => (congrArg Prod.fst (hjΨ x)).symm.trans_lt (hx.2 i hi)
    obtain ⟨n, hnc, hn⟩ := hn
    have h1 {z : ℝ × (R.vertex (raise _ a)).Space} (hz : z ∈ e.source) :
        (e z).1 ∈ stillRegion Z.ball (embed (raise _ a)) ∧
          (j (e z) : ℝ × S3) = (z.1, χ a (R.homeo _ z.2)) := by
      have h2 := het z hz
      obtain ⟨h2, b, h3, h4⟩ := h2
      have h5 := h4.trans (hKm ⟨_, ha'⟩ (b, z.2))
      have h6 : (e z).1 ∈ stillRegion Z.ball (embed (raise _ a)) :=
        (congrArg (· ∈ stillRegion Z.ball _) h5).mpr (hstill a h3 rfl)
      exact ⟨h6, (hjΨ (e z)).trans (Prod.ext h2 ((congrArg Prod.snd
        (h.apply_of_mem_stillRegion a h6)).trans (congrArg (fun p : ℝ × S3 => χ a p.2) h5)))⟩
    have h2 : IsOpen {z : ℝ × (R.vertex (raise _ a)).Space | z.1 ∈ J} := hJ.preimage continuous_fst
    refine exists_isStaticTerm huv hU hQt (θ := fun l (x : p.part) =>
        officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l x.1)
      (isCollarTerm_collarTerm hd) hus hsv hb ha (S a) (hV a _)
      (e := e.restrOpen _ h2) (he.restrOpen h2) ?_ (fun z hz => hB _ (notMem_changeSet (h1 hz.1).1))
      (fun z hz => ?_) (w := n) ?_ (fun z hz hz' => ?_) hQ'
    · filter_upwards [hes, hJ.mem_nhds ht₀] with t h3 h4 y using ⟨h3 y, h4⟩
    · exact (congrArg (fun p : ℝ × S3 => (p.1, toQuaternion p.2)) (h1 hz.1).2).trans
        (congrArg (Prod.mk z.1) ((hS a).point_eq z.2).symm)
    · exact hnc.mono fun z hz => ⟨hz.1.2, hz.2⟩
    · have h3 : lift z.2 ∈ (regular : Set (Cover (𝓡 3) (R.vertex (raise _ a)).Space)) :=
        (S a).mem_regular _ (by rwa [proj_lift])
      have h4 := hUU.apply trivial
        ((he.toIsIdentification.isPositive.lift_mem_regular_iff hz.1).2 ⟨trivial, h3⟩)
      have h5 := hn (e z) z.1 hz.2 z.2 hz' (h1 hz.1).2
      exact ⟨h5.1, fun q => (DFunLike.congr_fun h4 _).trans (h5.2 q)⟩

end FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics
