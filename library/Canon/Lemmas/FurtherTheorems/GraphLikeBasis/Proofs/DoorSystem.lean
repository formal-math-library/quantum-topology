/-
The maps of the upper lollipops at a hole of a cut cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Nets
import Canon.Bridge.Proofs.GilmerMasbaum.SectorChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripFunctor

/-!
# The maps of the upper lollipops at a hole

The cylinder over a surface with one banded point is cut round a hole below the lines over the
point.  The upper lollipops with weighted rings give linear maps of the vectors of the cut surface.
After a lower lollipop they are the maps of the band between the petals of the two lollipops.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDoorChart.exists_maps`
-/

noncomputable section

open BordismB hiding cylinder
open CategoryTheory Function GilmerMasbaum FurtherNotions.PointAction Set
open Canon (PlanarMatching TLCat)
open Canon.BHMVPlanar (PetalBox mirror netHeight petalCentre petalRow sectorInv slabMap stripRow
  vColour)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open Canon.TL (basis diagram)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling PointStateSpace cableRow integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Manifold ContDiff Polynomial

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {p : ℕ} {A : ℂˣ}

/-- Without points every linear map of the classes is one of the vectors. -/
theorem exists_stateMap_empty {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : RawSpace p A (BandedPoints.empty T) →ₗ[ℂ] V) :
    ∃ U : PointStateSpace p A (BandedPoints.empty T) →ₗ[ℂ] V, U ∘ₗ toState p A _ = f :=
  exists_stateMap f fun _ ⟨i, _⟩ => i.elim0

/-- A planar tangle lies between the levels of its sides. -/
theorem snd_mem_of_isPlanarTangle {m n k : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {u v : ℝ}
    {Z : Set (ℝ × ℝ)} {M : PlanarMatching m n} (h : IsPlanarTangle x y u v Z M k) {z : ℝ × ℝ}
    (hz : z ∈ Z) : z.2 ∈ Icc u v := by
  obtain ⟨K, O, hKO, hK, hO, -⟩ := h.exists_pieces
  rw [hKO] at hz
  rcases hz with hz | hz <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  exacts [((hK k).2.2.2.2 z hk).1, Ioo_subset_Icc_self ((hO k).2.2 z hk)]

/-- A drawing turned upside down, in the strip of levels from `-1` to `1`. -/
theorem IsDrawing.isPlanarTangle_sectorInv {m n k : ℕ} {D : PlanarMatching m n} {Z : Set (ℝ × ℝ)}
    (h : IsDrawing D.reflect k Z) :
    IsPlanarTangle (stripRow (cableRow (3 / 2) m)) (stripRow (cableRow (3 / 2) n)) (-1) 1
      (sectorInv '' (mirror (netHeight 1) '' Z)) D k := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  have h' := Canon.BHMVPlanar.IsPlanarTangle.mirror h.isPlanarTangle (netHeight 1)
  rw [PlanarMatching.reflect_reflect, hY, show (7 : ℝ) - 9 = -2 by norm_num,
    show (7 : ℝ) - -2 = 9 by norm_num] at h'
  rw [hY]
  have hend : ∀ z, sectorInv (Canon.Skein.stripEnd (cableRow (3 / 2) m) (cableRow (3 / 2) n)
      (-2) 9 z) = Canon.Skein.stripEnd (stripRow (cableRow (3 / 2) m))
        (stripRow (cableRow (3 / 2) n)) (-1) 1 z := by
    rintro (r | r) <;> refine Prod.ext rfl ?_ <;> norm_num [sectorInv, Canon.Skein.stripEnd]
  refine tangle_image h' Canon.BHMVPlanar.continuous_sectorInv
    Canon.BHMVPlanar.injective_sectorInv ?_ fun q hq => ?_
  · rintro (r | r)
    · exact (congrArg (fun t => sectorInv (t, -2)) (strandPlace_zero m r)).trans (hend (.inl r))
    · exact (congrArg (fun t => sectorInv (t, 9)) (strandPlace_zero n r)).trans (hend (.inr r))
  · simp only [sectorInv, mem_Icc] at hq ⊢
    exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩,
      Or.imp (fun h => by linarith) fun h => by linarith⟩

/-- The vectors of the diagrams in the strip over the banded point `i`. -/
def stripState (i : Fin P.count) (c : Fin P.count → ℕ) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ} (n m : ℕ) :
    (TLCat.of δ m ⟶ TLCat.of δ n) →ₗ[ℂ] RawSpace p A (P.recolour (update c i m)) →ₗ[ℂ]
      PointStateSpace p A (P.recolour (update c i n)) :=
  LinearMap.compRight ℂ (toState p A _) ∘ₗ stripMap i c hp hA m n

variable {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}
  (hP : P.count = 1) (hDC : D.IsGluing C (cylinder S) l₁ l₂)
  (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
  (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v) (c : Fin P.count → ℕ)
include hΦ

include hP hτ in
/-- **Upper lollipops** over all diagrams, off the rings round their petals. -/
theorem IsDoorChart.exists_upperLollipops (n b : ℕ)
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) 0 b)
    (R : PlanarMatching (petalSize ![b]) n) :
    ∃ (T₂ : Set (ℝ × ℝ)) (V : Set (cylinder S).toBordismB.carrier),
      IsPlanarTangle (petalRow ![b]) (cableRow (3 / 2) n) (netHeight 1 + 4 / 5) 9 T₂ R 0 ∧
      (∀ z ∈ T₂, |z.1 - 3| < 2) ∧
      IsDrawnTangle P (update c i n) (fun _ => 0) (fun _ => upperDrawing b T₂) V ∧
      Disjoint V (range l₁) ∧ Disjoint V ((Φ ∘ turnOver ∘ slabMap B.chart) ''
        {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) := by
  obtain ⟨T, hT⟩ := exists_upperTangles
  obtain ⟨h1, h2, h3, h4⟩ := hT b n R
  obtain ⟨T', hT'⟩ := exists_lowerTangles
  have h5 := disjoint_lowerSet_upperSet_cylinder (e := 0) (c := 0)
    (fun j => Fin.cases B (fun j => j.elim0) j) (hT' 0 0 (PlanarMatching.id 0)).1 h1
  obtain ⟨V, h6, h7, h8⟩ := exists_upperTangle (c := c) hP hΦ hτ B
    (fun z hz => (snd_mem_of_isPlanarTangle h1 hz).2) h4 h3 (disjoint_union_left.1 h5).2
  exact ⟨_, V, h1, fun z hz => (h2 z hz).trans (by norm_num), h6, h7, h8⟩

include hDC in
/-- **Upper lollipops with rings** run through the outgoing part. -/
theorem IsDoorChart.isThrough_rings {a b n : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) {T₂ : Set (ℝ × ℝ)}
    {V : Set (cylinder S).toBordismB.carrier}
    (hV : IsDrawnTangle P (update c i n) (fun _ => 0) (fun _ => upperDrawing b T₂) V)
    (hV₁ : Disjoint V (range l₁)) (hV₂ : Disjoint V ((Φ ∘ turnOver ∘ slabMap B.chart) ''
      {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5})) {σ : Finset ℝ} {η : ℝ}
    (hη : 0 < η)
    (hσ : ∀ t ∈ σ, |t| + η < 3 / 4 ∧ ∀ t' ∈ σ, t ≠ t' → 2 * η < |t - t'|) :
    IsThrough (BandedPoints.empty T) (P.recolour (update c i n)) C.toBordismB
        (l₂ ⁻¹' (V ∪ (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η)) ∧
      l₂ '' (l₂ ⁻¹' (V ∪ (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η)) =
        V ∪ (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η := by
  have hsub := image_mono (f := Φ ∘ turnOver ∘ slabMap B.chart)
    (ringSet_subset fun t ht => (hσ t ht).1)
  have hoff : ∀ z ∈ V ∪ (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet σ η, z ∉ range l₁ := fun z hz =>
    disjoint_left.1 (disjoint_union_left.2 ⟨hV₁, (hΦ.disjoint_rings B).mono_left hsub⟩) hz
  obtain ⟨k, b, W, hb, hbs, -⟩ := hΦ.exists_bands B hη fun t ht => (hσ t ht).2
  rw [← hbs] at hoff hsub ⊢
  exact ⟨isThrough_preimage_union hDC hV hb (hV₂.symm.mono_left hsub) hoff,
    image_preimage_eq_of_subset fun z hz =>
      (hDC.1.range_union.ge (mem_univ z)).resolve_left (hoff z hz)⟩

include hP in
/-- A drawn tangle lies over the places of the coordinates round the hole. -/
theorem IsDoorChart.exists_snd_eq {c c' : Fin P.count → ℕ} {Z : Fin P.count → Set (ℝ × ℝ)}
    {V : Set (cylinder S).toBordismB.carrier} (hV : IsDrawnTangle P c c' Z V)
    {z : (cylinder S).toBordismB.carrier} (hz : z ∈ V) :
    ∃ q, (cylinderDiffeomorph S.surface (Φ q)).2 = (cylinderDiffeomorph S.surface z).2 := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := hV.exists_picture hP i
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := hp.subset_pictureWindow hw
  exact ⟨_, (hΦ.line _ (window_arg_mem hw'.1) 0).2.trans
    (pictureChart_coords stripLevel_spec.1 i hw'.2).2.symm⟩

variable {c} in
omit hΦ in
include hP in
/-- The drawing of a lower lollipop lies over the interval. -/
theorem IsLowerLollipop.abs_sub_lt {a m : ℕ} {T₁ : Set (ℝ × ℝ)} {W : Set D.toBordismB.carrier}
    (hW : IsLowerLollipop P i c l₁ l₂ a m T₁ W) {z : ℝ × ℝ} (hz : z ∈ T₁) : |z.1 - 3| < 3 / 2 := by
  obtain ⟨N, M, b, a, hp, -⟩ := hW.isDrawnTangle.exists_picture hP i
  exact hp.over_interval (mirror (netHeight 1) z) (hp.core_subset (.inl (.inl ⟨z, .inl hz, rfl⟩)))

/-- **The maps of the upper lollipops.** -/
theorem IsDoorChart.exists_maps (hP : P.count = 1) (hd : d ≤ 1 / 20)
    (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) [Nonempty T.surface.carrier]
    [ConnectedSpace C.toBordismB.carrier] (e : ℕ) :
    ∃ N : ∀ b, ℂ[X] → (TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) →
        PointStateSpace p A (BandedPoints.empty T) →ₗ[ℂ]
          PointStateSpace p A (P.recolour (update c i (e + e))),
      (∀ {a m k : ℕ} {T₁ : Set (ℝ × ℝ)} {M : PlanarMatching m (petalSize ![a])}
        {W : Set D.toBordismB.carrier},
        IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) T₁ M k →
        ∀ hW : IsLowerLollipop P i c l₁ l₂ a m T₁ W,
          IsDoorMap N (stripState i c hp hA (e + e)) A a (δ ^ k • diagram δ M)
            (toState p A _ ∘ₗ throughMap hp hA (hW.isThrough hDC))) ∧
      (∀ b R, ∀ q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j),
        ∀ y ∈ connectedLattice p A (BandedPoints.empty T),
          N b q (diagram δ R) y ∈ connectedLattice p A _) ∧
      ∀ D : ℂ → S.surface.carrier, Injective D →
        (∀ q, (cylinderDiffeomorph S.surface (Φ q)).2 ∈ D '' Metric.ball 0 1) →
        ∀ (w : ℂ) (y y' : RawSpace p A (BandedPoints.empty T)),
          (∀ U (hU : IsThrough (BandedPoints.empty T) (P.recolour (update c i (e + e)))
              C.toBordismB U),
            (∀ u ∈ U, (cylinderDiffeomorph S.surface (l₂ u)).2 ∉ D '' Metric.sphere 0 1) →
              toState p A _ (throughMap hp hA hU y) =
                w • toState p A _ (throughMap hp hA hU y')) →
          ∀ b q g, N b q g (toState p A _ y) = w • N b q g (toState p A _ y') := by
  classical
  obtain ⟨G, ε, B, hB⟩ := Canon.BHMVPlanar.exists_sectorBoxes
  obtain ⟨σ, η, hσ⟩ := exists_ringLevels
  choose T₂ V hT₂ hT₂' hV hV₁ hV₂ using fun b (R : PlanarMatching (petalSize ![b]) (e + e)) =>
    hΦ.exists_upperLollipops hP hτ c (e + e) b (B ![0] ![b] 0) R
  have hthr := fun b R k => hΦ.isThrough_rings hDC c (B ![0] ![b] 0) (hV b R) (hV₁ b R) (hV₂ b R)
    (hσ k).2.1 (hσ k).2.2
  choose hU hUs using hthr
  choose u hu using fun b R k =>
    exists_stateMap_empty (toState p A _ ∘ₗ throughMap hp hA (hU b R k))
  refine ⟨fun b q g => ∑ R, ∑ k ∈ Finset.range (q.natDegree + 1),
    ((basis δ _ _).repr g R * q.coeff k) • u b R k, ?_, ?_, ?_⟩
  · intro a m k T₁ M W hT₁ hW b q g hq x
    obtain ⟨T', hT'⟩ := exists_lowerTangles
    choose W' hW' using fun R => exists_isLowerLollipop (c := c) hP hDC hΦ hd hτ
      (fun z hz => (snd_mem_of_isPlanarTangle (hT' a m R).1 hz).1) (hT' a m R).2.2.2
      (hT' a m R).2.2.1
    choose Z hZ using fun v : PlanarMatching m (e + e) => exists_isDrawing v.reflect
    choose Y hY using fun v => (hZ v).exists_isDrawnTangle (B := P) i c
    have hchart : (B ![a] ![b] 0).chart = (B ![0] ![b] 0).chart :=
      (hB _ _ _).1.trans (hB _ _ _).1.symm
    have hrow : ∀ {n : ℕ} (r : Fin n), |cableRow (3 / 2) n r - 3| < 2 := fun r =>
      lt_of_eq_of_lt (congrArg (fun t => |t - 3|) (strandPlace_zero _ r).symm)
        (((strandPlace_spec _).2 r).trans (by norm_num))
    have hinj : ∀ {n : ℕ}, Function.Injective (cableRow (3 / 2) n) := fun {n} r r' h =>
      (strandPlace_spec n).1.injective ((strandPlace_zero n r).trans (h.trans
        (strandPlace_zero n r').symm))
    set T₁' : Option (PlanarMatching m (petalSize ![a])) → Set (ℝ × ℝ) :=
      fun j => j.elim T₁ (T' a m)
    set M' : Option (PlanarMatching m (petalSize ![a])) → PlanarMatching m (petalSize ![a]) :=
      fun j => j.elim M id
    set k' : Option (PlanarMatching m (petalSize ![a])) → ℕ := fun j => j.elim k fun _ => 0
    set W₁ : Option (PlanarMatching m (petalSize ![a])) → Set D.toBordismB.carrier :=
      fun j => j.elim W W'
    have h₁ : ∀ j, IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) (T₁' j)
        (M' j) (k' j) := Option.rec hT₁ fun R => (hT' a m R).1
    have h₃ : ∀ j, IsLowerLollipop P i c l₁ l₂ a m (T₁' j) (W₁ j) := Option.rec hW hW'
    have h₂ : ∀ j, ∀ z ∈ T₁' j, |z.1 - 3| < 2 := fun j z hz =>
      ((h₃ j).abs_sub_lt hP hz).trans (by norm_num)
    have hsum : ∀ {m n : ℕ} (g : TLCat.of δ m ⟶ TLCat.of δ n),
        ∑ R, (basis δ m n).repr g R • diagram δ R = g := fun g =>
      (Finset.sum_congr rfl fun R _ => by rw [basis_apply]).trans ((basis δ _ _).sum_repr g)
    have key := sum_throughMap_door_eq (P := P.recolour (update c i m))
      (Q := P.recolour (update c i (e + e))) hp hA hδ hδ0 hDC (B ![a] ![b]) hq.1 hq.2
      (fun r => hrow r) (fun r => hrow r) hinj hinj (fun R => (basis δ _ _).repr g R) (M := M')
      (r := some) (fun _ => rfl) h₁ h₂ (hT₂ b) (hT₂' b) (τ := σ)
      (fun k _ => ⟨(hσ k).1, fun t ht => by linarith [((hσ k).2.2 t ht).1, (hσ k).2.1]⟩)
      (fun v => (hZ v).isPlanarTangle_sectorInv) (fun v z hz => ?_) (fun j => (h₃ j).isThrough hDC)
      (hU b) (fun v => (hY v).isThrough) (fun F t WZ j₁ j₂ X g₁ g₂ hj hg => ?_) none
      (cV := fun v => (basis δ _ _).repr ((δ ^ k • diagram δ M) ≫
        Canon.TL.petalBand δ ![a] ![b] ≫ g) v) ?_
    · have hx' : toState p A _ ∘ₗ _ = _ := congrArg (toState p A _ ∘ₗ ·) key
      replace hx' := LinearMap.congr_fun hx' x
      simp only [pow_zero, inv_one, mul_one, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul] at hx'
      refine Eq.trans ?_ (hx'.trans (congrArg _ ?_))
      · simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun k _ => congrArg _ ?_
        exact LinearMap.congr_fun (hu b R k) _
      · conv_rhs => rw [← hsum ((δ ^ k • diagram δ M) ≫ Canon.TL.petalBand δ ![a] ![b] ≫ g)]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_smul, LinearMap.smul_apply]
        refine congrArg _ ?_
        have h := drawnMap_eq i c hp hA hδ hδ0 (hZ v) (hY v)
        rw [pow_zero, one_smul] at h
        exact congrArg (toState p A _) (LinearMap.congr_fun h x)
    · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
      have := abs_lt.1 ((hZ v).over_interval w hw)
      simp only [sectorInv, mirror, abs_lt]
      constructor <;> linarith
    · have h := hΦ.exists_links hP hτ (B ![a] ![b]) h₁ h₂ (hT₂ b) (hT₂' b) h₃ (hV b) (hV₁ b)
        (fun r => hchart ▸ hV₂ b r) hσ (Z := fun v => stripDrawings i c (Z v)) ?_ hY F t WZ hj hg
      · obtain ⟨Φ', O, L, L', h4, h5, h6, h7, h8, h9⟩ := h
        refine ⟨Φ', O, L, L', h4, h5, fun j R k _ => h6 j R k, fun v => ?_, fun j R k _ => ?_, h9⟩
        · exact update_self (f := fun l => strandLines (c l) (Icc (-2) 9)) i (Z v) ▸ h7 v
        · rw [hUs, ← hchart]
          exact h8 j R k
      · intro v z hz
        rw [stripDrawings, update_self] at hz
        exact ⟨(hZ v).over_interval z hz, snd_mem_of_isPlanarTangle (hZ v).isPlanarTangle hz⟩
    · rw [hsum, hsum]
      exact (Linear.smul_comp _ _ _ _ _ _).symm
  · intro b R q hq y hy
    obtain ⟨y, rfl⟩ := surjective_toState y
    have h := hΦ.sum_throughMap_mem_connectedLattice (B ![0] ![b] 0) hDC hp2 hp hA hq hσ (hV₂ b R)
      (hU b R) (fun _ => rfl) hy
    convert h using 1
    rw [LinearMap.sum_apply, Finset.sum_eq_single R (fun R' _ h => ?_) (by simp), map_sum,
      LinearMap.sum_apply]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← basis_apply, Module.Basis.repr_self_apply, if_pos rfl, one_mul, map_smul,
        LinearMap.smul_apply, ← LinearMap.comp_apply, hu, LinearMap.comp_apply]
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← basis_apply, Module.Basis.repr_self_apply, if_neg h.symm, zero_mul, zero_smul,
        LinearMap.zero_apply]
  · intro D hD hDΦ w y y' h b q g
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (u b R k), hu, smul_comm]
    refine congrArg _ (h _ (hU b R k) fun z hz hz' => ?_)
    obtain ⟨q, hq⟩ : ∃ q, (cylinderDiffeomorph S.surface (Φ q)).2 =
        (cylinderDiffeomorph S.surface (l₂ z)).2 := by
      rcases hz with hz | ⟨q, -, hq⟩
      exacts [hΦ.exists_snd_eq hP (hV b R) hz, ⟨_, congrArg _ hq⟩]
    obtain ⟨x, hx, hx'⟩ := hDΦ q
    obtain ⟨x', hx₁, hx₁'⟩ := hz'
    obtain rfl : x = x' := hD (hx'.trans (hq.trans hx₁'.symm))
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx₁)

end FurtherTheorems.GraphLikeBasis

end
