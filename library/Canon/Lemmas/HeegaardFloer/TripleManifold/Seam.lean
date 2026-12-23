/-
The seam of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.HeegaardFloer.TripleManifold.WallCorner
import Canon.Lemmas.Manifold.SmallFundamentalCycle
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle

/-!
# The seam of the four-manifold of a Heegaard triple

A fundamental cycle of the four-manifold of a Heegaard triple is the sum of a chain on one side of
the wall and a chain on the other.  The part near the wall of the boundary of the first one has its
own boundary over the last vertex, where it takes the values of a fundamental cycle of the surface.

The sign is found at a point of the wall over the interior of the triangle, by the outward
convention for boundaries of chains, used once for the half of the manifold and once for the upper
part of the wall.

## Main results

* `FloerAnalysis.TripleManifold.IsWall.exists_seam`.
-/

open Set Topology Function AlgebraicTopology
open BordismPresentation.SignatureLayer
open Manifold (halfLineCoord halfLineMk)
open PlanarDomain (planeOrientation)
open FurtherNotions.PantsBundle
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- A chain each of whose simplices lies in a set or in one of a family is the sum of a chain of the
set and a chain each of whose simplices lies in one of the family. -/
theorem exists_eq_add_of_forall_mem_insert {X : Type} [TopologicalSpace X] {V : Set X}
    {𝒰 : Set (Set X)} {n : ℕ} {z : singularChain X n}
    (hz : ∀ τ ∈ z.support, ∃ T ∈ insert V 𝒰, ∀ t, SingularSimplex.toMap τ t ∈ T) :
    ∃ a ∈ singularChainsIn X V n, ∃ b : singularChain X n,
      (∀ τ ∈ b.support, ∃ T ∈ 𝒰, ∀ t, SingularSimplex.toMap τ t ∈ T) ∧ z = a + b := by
  classical
  refine ⟨z.filter fun τ => ∀ t, SingularSimplex.toMap τ t ∈ V,
    (mem_singularChainsIn_iff _).2 fun τ hτ => ?_,
    z.filter fun τ => ¬ ∀ t, SingularSimplex.toMap τ t ∈ V,
    fun τ hτ => ?_, (Finsupp.filter_add_filter_not _ _).symm⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    obtain ⟨T, hT | hT, hTτ⟩ := hz τ hτ.1
    · exact absurd (hT ▸ hTτ) hτ.2
    · exact ⟨T, hT, hTτ⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] {h : Space ι ≃ₜ X}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {o : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Set (Manifold3.handlebody d)} {ρ : C(Manifold3.handlebody d, ℝ)}
  {G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)} {W : C(X, ℝ)} {H : C(I × X, X)}

/-- The part of the boundary of the half near the wall represents, in the coordinates of the height
and the surface, the orientation opposite to the product one. -/
theorem IsWall.isLocalCycleAt_push_height (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hι : ∀ i, Injective (ι i))
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X, shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h)) (y : S)
    {R : X → S} (hR : ∀ q, R (base h q) = q.2)
    {pr : C(strip h W, EuclideanHalfSpace 1 × S)}
    (hpr : ∀ x, pr x = (halfLineMk (1 - height h x), R (H (1, x))))
    {a : singularChain X (2 + 1 + 1)} (ha : a ∈ singularChainsIn X {x | W x < 1 / 4} (2 + 1 + 1))
    (hloc : Manifold.IsLocalCycleAt o a
      (inner h (cornerProd (halfLineMk (1 / 8), (halfLineMk 1, y)))))
    {c : singularChain (strip h W) (2 + 1)} {r : singularChain X (2 + 1)}
    (hr : r ∈ singularChainsIn X {x | W x < 1 / 4 ∧ height h x ≠ 0} (2 + 1))
    (hd : singularChainBoundary X (2 + 1 + 1) a =
      singularChainPush (2 + 1) ((ContinuousMap.id X).restrict (strip h W)) c + r)
    (hc : singularChainBoundary _ (2 + 1) c ∈
      singularChainsIn _ {x : strip h W | height h x ≠ 0} 2) :
    Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod oS)) (singularChainPush (2 + 1) pr c)
      (halfLineMk 1, y) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  let κ : C(EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × S), X) := (inner h).comp cornerProd
  have hκ : ∀ p, W (κ p) = fall (1 / 8) (halfLineCoord p.1) ∧
      height h (κ p) = fall 1 (halfLineCoord p.2.1) ∧ R (κ p) = p.2.2 := fun p =>
    ⟨(hw.wall_corner p).1, (hw.wall_corner p).2, hR _⟩
  have hmk : ∀ {t : ℝ}, 0 < t → halfLineCoord (halfLineMk t) = t := fun ht =>
    Manifold.halfLineCoord_mk_of_nonneg ht.le
  have hh : Continuous (height h) := continuous_height
  have h0κ : height h (κ (halfLineMk (1 / 8), (halfLineMk 1, y))) = 0 := by
    rw [(hκ _).2.1, hmk one_pos, (fall_eq_zero_iff one_pos).2 rfl]
  -- the part of the fibre coordinate `y` on the segment to the right of the point
  set K : Set X := base h '' {q | 0 ≤ (wallCoord q.1).re ∧ (wallCoord q.1).im = 0 ∧ q.2 = y} with hK
  have hKc : IsClosed K := by
    have : CompactSpace triangle := isCompact_iff_compactSpace.1 isCompact_triangle
    have h1 : Continuous fun q : triangle × S => wallCoord q.1 :=
      continuous_wallCoord.comp (continuous_subtype_val.comp continuous_fst)
    exact (((isClosed_le continuous_const (Complex.continuous_re.comp h1)).inter
      ((isClosed_eq (Complex.continuous_im.comp h1) continuous_const).inter (isClosed_eq
        continuous_snd continuous_const))).isCompact.image (base h).continuous).isClosed
  have hKm : ∀ x ∈ K, 0 ≤ W x ∧ height h x = 0 ∧ R x = y := by
    rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    have h4 := (congrArg wallCoord (shadow_base h q)).symm.trans (hw.wallCoord_shadow q)
    rw [h4] at h1 h2
    exact ⟨h1, h2, (hR q).trans h3⟩
  have hA : IsOpen {x | W x < 1 / 4} := isOpen_lt W.continuous continuous_const
  have hL : IsOpen (strip h W) := ((isOpen_lt continuous_const W.continuous).inter hA).inter
    (isOpen_lt continuous_const hh)
  have hfall : ∀ {s : ℝ} (_ : 0 < s) (t : EuclideanHalfSpace 1), |fall s (halfLineCoord t)| ≤ s :=
    fun hs t => abs_fall_le hs (Manifold.halfLineCoord_nonneg t)
  have hfall0 : ∀ {s : ℝ}, 0 < s → fall s (halfLineCoord (halfLineMk 0)) = s := fun {s} hs => by
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, fall, min_eq_left (by linarith), sub_zero]
  have hprq : ∀ x, pr x = (halfLineMk 1, y) → height h x = 0 ∧ R (H (1, x)) = y := fun x hx => by
    rw [hpr] at hx
    have h1 := congrArg halfLineCoord (congrArg Prod.fst hx)
    rw [hmk one_pos, Manifold.halfLineCoord_mk] at h1
    refine ⟨?_, congrArg Prod.snd hx⟩
    rcases max_choice (1 - height h x) 0 with h2 | h2 <;> rw [h2] at h1 <;> linarith
  refine isLocalCycleAt_push_of_isLocalCycleAt (A := {x | W x < 1 / 4}) (L := strip h W)
    (N := {x | W x < 1 / 4} ∩ Kᶜ) (s := 1 / 8) (o := -(BordismB.halfLine.prod oS)) (by simp)
    (by simp) (isInteriorPoint_halfLineMk one_pos BoundarylessManifold.isInteriorPoint)
    (by norm_num) κ (fun e he => ?_) ?_ hA hL (hA.inter hKc.isOpen_compl) ?_ (fun p => ?_)
    (fun p => ?_) (fun p hp => ?_) pr (fun x hx hxq => ?_) ?_ ha hloc ?_ hd ?_
  · rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_neg] at he
    have h1 := isLocalCycleAt_push_inner hι hb ho (fun h1 => height_ne_zero ?_ h0κ)
      (isLocalCycleAt_push_cornerProd y he)
    · exact (singularChainPush_comp (3 + 1) (inner h) cornerProd e).symm ▸ h1
    · exact (shadow_base h _).symm ▸ h1
  · exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h1 =>
      height_ne_zero (hb _ h1) h0κ
  · rintro x ⟨hx, hx0⟩
    by_cases hxK : x ∈ K
    · obtain ⟨h1, h2, h3⟩ := hKm x hxK
      refine Or.inl ⟨⟨h1.lt_of_ne fun h4 => hx0 ?_, hx⟩, by
        show _ < height h x
        rw [h2]
        norm_num⟩
      obtain ⟨q, hq, rfl⟩ := hxK
      refine congrArg (base h) (Prod.ext (Subtype.ext (wallCoord_injective ?_)) hq.2.2)
      refine (congrArg wallCoord (shadow_base h q)).symm.trans ((hw.wallCoord_shadow q).trans ?_)
      refine Eq.trans ?_ (wallCoord_corner (halfLineMk (1 / 8), halfLineMk 1)).symm
      rw [h2, ← h4, hmk (by norm_num), hmk one_pos, (fall_eq_zero_iff (by norm_num)).2 rfl,
        (fall_eq_zero_iff one_pos).2 rfl]
      rfl
    · exact Or.inr ⟨hx, hxK⟩
  · show W (κ p) < 1 / 4
    rw [(hκ p).1]
    linarith [(abs_le.1 (hfall (s := 1 / 8) (by norm_num) p.1)).2]
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < W (κ _)
      rw [(hκ _).1, hfall0 (by norm_num)]
      norm_num
    · show W (κ _) < 1 / 4
      rw [(hκ _).1, hfall0 (by norm_num)]
      norm_num
    · show _ < height h (κ _)
      rw [(hκ _).2.1]
      linarith [(abs_le.1 (hfall one_pos p.1)).1]
  · refine ⟨?_, fun hpK => hp ?_⟩
    · show W (κ p) < 1 / 4
      rw [(hκ p).1]
      linarith [(abs_le.1 (hfall (s := 1 / 8) (by norm_num) p.1)).2]
    · obtain ⟨h1, h2, h3⟩ := hKm _ hpK
      rw [(hκ p).1] at h1
      rw [(hκ p).2.1] at h2
      rw [(hκ p).2.2] at h3
      refine ⟨(fall_nonneg_iff (by norm_num)).1 h1, Prod.ext (Manifold.halfLine_ext ?_) h3⟩
      rw [hmk one_pos]
      exact (fall_eq_zero_iff one_pos).1 h2
  · obtain ⟨h1, h2⟩ := hprq x hxq
    obtain ⟨q, hq⟩ := hw.exists_base_eq hρ x.2.1.1 x.2.1.2 h1
    have h3 := (congrArg wallCoord (shadow_base h q)).symm.trans (hw.wallCoord_shadow q)
    rw [hq, h1] at h3
    rw [← hq] at h2
    exact hx.2 ⟨q, ⟨h3 ▸ le_of_lt x.2.1.1, h3 ▸ rfl,
      (hR q).symm.trans ((congrArg R (hw.push_base 1 q)).symm.trans h2)⟩, hq⟩
  · have h1 : Filter.Tendsto (fun x : EuclideanHalfSpace 1 × S => halfLineCoord x.1)
        (𝓝 (halfLineMk 1, y)) (𝓝 1) := by
      have h2 := (Manifold.continuous_halfLineCoord.comp continuous_fst).tendsto
        ((halfLineMk 1, y) : EuclideanHalfSpace 1 × S)
      rwa [show (halfLineCoord ∘ Prod.fst) ((halfLineMk 1, y) : EuclideanHalfSpace 1 × S) = 1 from
        hmk one_pos] at h2
    filter_upwards [h1.eventually_lt_const one_lt_two] with x hx
    rw [hpr]
    refine Prod.ext ?_ ?_
    · show halfLineMk (1 - height h (κ (halfLineMk 0, x))) = x.1
      rw [(hκ _).2.1, fall, min_eq_left (by linarith), sub_sub_cancel, Manifold.halfLineMk_coord]
    · show R (H (1, κ (halfLineMk 0, x))) = x.2
      rw [show H (1, κ (halfLineMk 0, x)) = κ (halfLineMk 0, x) from hw.push_base 1 _]
      exact (hκ _).2.2
  · exact singularChainsIn_mono (show {x | W x < 1 / 4 ∧ height h x ≠ 0} ⊆ {x | W x < 1 / 4} ∩ Kᶜ
      from fun x hx => ⟨hx.1, fun hxK => hx.2 (hKm x hxK).2.1⟩) _ hr
  · exact singularChainPush_mem_singularChainsIn 2 pr (S := {x : strip h W | height h x ≠ 0})
      (T := {(halfLineMk 1, y)}ᶜ) (fun x hx hxq => hx (hprq x hxq).1) hc

/-- The upper part of the boundary of the part of the seam near the wall represents the orientation
of the surface. -/
theorem IsWall.isLocalCycleAt_push_fibreCoord (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hι : ∀ i, Injective (ι i))
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X, shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h)) (y : S)
    {R : X → S} (hR : ∀ q, R (base h q) = q.2) {Q : C(strip h W, S)} (hQ : ∀ x, Q x = R (H (1, x)))
    {a : singularChain X (2 + 1 + 1)} (ha : a ∈ singularChainsIn X {x | W x < 1 / 4} (2 + 1 + 1))
    (hloc : ∀ x, W x = 0 → height h x = 0 → Manifold.IsLocalCycleAt o a x)
    {c : singularChain (strip h W) (2 + 1)} {r : singularChain X (2 + 1)}
    (hr : r ∈ singularChainsIn X {x | W x < 1 / 4 ∧ height h x ≠ 0} (2 + 1))
    (hd : singularChainBoundary X (2 + 1 + 1) a =
      singularChainPush (2 + 1) ((ContinuousMap.id X).restrict (strip h W)) c + r)
    {e f : singularChain (strip h W) (1 + 1)}
    (he : e ∈ singularChainsIn _ {x : strip h W | 0 < height h x} (1 + 1))
    (hf : f ∈ singularChainsIn _ {x : strip h W | height h x < 0} (1 + 1))
    (hc : singularChainBoundary _ (2 + 1) c = e + f) (he0 : singularChainBoundary _ (1 + 1) e = 0) :
    Manifold.IsLocalCycleAt oS (singularChainPush (1 + 1) Q e) y := by
  have hh : Continuous (height h) := continuous_height
  let pr : C(strip h W, EuclideanHalfSpace 1 × S) := ⟨fun x => (halfLineMk (1 - height h x), Q x),
    (Manifold.continuous_halfLineMk.comp (continuous_const.sub
      (hh.comp continuous_subtype_val))).prodMk Q.continuous⟩
  have hpr : ∀ x, halfLineCoord (pr x).1 = max (1 - height h x) 0 := fun x =>
    Manifold.halfLineCoord_mk _
  have h1 := hw.isLocalCycleAt_push_height hρ hι hb ho y hR (pr := pr)
    (fun x => Prod.ext rfl (hQ x)) ha (hloc _ ?_ ?_) hr hd ?_
  · have h2 := isLocalCycleAt_push_snd (by simp) BoundarylessManifold.isInteriorPoint h1
      (t := singularChainPush (1 + 1) pr e) (r := singularChainPush (1 + 1) pr f) ?_ ?_ ?_ ?_
    · exact (singularChainPush_comp (1 + 1) ⟨Prod.snd, continuous_snd⟩ pr e).symm ▸ h2
    · refine singularChainPush_mem_singularChainsIn _ pr (fun x hx => ?_) he
      show halfLineCoord (pr x).1 < 1
      rw [hpr]
      exact max_lt (by linarith [show 0 < height h x from hx]) one_pos
    · refine singularChainPush_mem_singularChainsIn _ pr (fun x hx => ?_) hf
      show 1 < halfLineCoord (pr x).1
      rw [hpr]
      exact (by linarith [show height h x < 0 from hx] : 1 < 1 - height h x).trans_le
        (le_max_left _ _)
    · refine (singularChainBoundary_singularChainPush (2 + 1) pr c).trans ?_
      exact (congrArg _ hc).trans (map_add _ _ _)
    · rw [singularChainBoundary_singularChainPush, he0, map_zero]
  · rw [(hw.wall_corner _).1, Manifold.halfLineCoord_mk_of_nonneg (by norm_num),
      (fall_eq_zero_iff (by norm_num)).2 rfl]
  · rw [(hw.wall_corner _).2, Manifold.halfLineCoord_mk_of_nonneg zero_le_one,
      (fall_eq_zero_iff one_pos).2 rfl]
  · rw [hc]
    exact Submodule.add_mem _ (singularChainsIn_mono (fun x hx => ne_of_gt hx) _ he)
      (singularChainsIn_mono (fun x hx => ne_of_lt hx) _ hf)

/-- Let a chain on the side of the second vertex represent the orientation at the wall, and let its
boundary be the sum of a chain of the boundary, of one near the upper part of the wall and of one
near its lower part.  The boundary of the sum of the last two takes the values of a fundamental
cycle of the surface. -/
theorem IsWall.exists_isFundamentalCycle_of_seam [Nonempty S] (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hι : ∀ i, Injective (ι i))
    (hY : ∀ i, Y ⊆ range (ι i)) (hb : ∀ x, x ∈ (𝓡∂ 4).boundary X ↔ shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h))
    {a : singularChain X (2 + 1 + 1)} (ha : a ∈ singularChainsIn X {x | W x < 1 / 4} (2 + 1 + 1))
    (hloc : ∀ x, W x = 0 → height h x = 0 → Manifold.IsLocalCycleAt o a x)
    {c : singularChain (strip h W) (2 + 1)} {s r : singularChain X (2 + 1)}
    (hs : s ∈ singularChainsIn X ((𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4}) (2 + 1))
    (hr : r ∈ singularChainsIn X {x | W x < 1 / 4 ∧ height h x < 0} (2 + 1))
    (hd : singularChainBoundary X (2 + 1 + 1) a =
      s + (singularChainPush (2 + 1) ((ContinuousMap.id X).restrict (strip h W)) c + r))
    (hc : singularChainBoundary X (2 + 1)
        (singularChainPush (2 + 1) ((ContinuousMap.id X).restrict (strip h W)) c + r) ∈
      singularChainsIn X ((𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4} ∩ {x | 0 < W x}) 2) :
    ∃ w : singularChain S (1 + 1), Manifold.IsFundamentalCycle oS w ∧
      singularChainBoundary S (1 + 1) w = 0 ∧
      ∀ Φ : singularCochain X ℝ (1 + 1), IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1) Φ)
          ((𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4} ∩ {x | 0 < W x}) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary X (2 + 1) (singularChainPush (2 + 1)
            ((ContinuousMap.id X).restrict (strip h W)) c + r)) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) (edge h) w) := by
  have hpush : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (c : singularChain X (2 + 1)),
      singularChainBoundary Y (2 + 1) (singularChainPush (2 + 1) f c) =
        singularChainPush (1 + 1) f (singularChainBoundary X (2 + 1) c) := fun f c =>
    singularChainBoundary_singularChainPush (2 + 1) f c
  set D : Set X := (𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4} ∩ {x | 0 < W x} with hD
  have hD1 : ∀ x ∈ D, shadow h x = vertex 2 := fun x hx =>
    hw.shadow_eq_vertex_two hρ hx.2 hx.1.2 ((hb x).1 hx.1.1)
  have hD2 : ∀ x ∈ D, height h x = 2 := fun x hx => height_eq_two (hD1 x hx)
  have hDL : D ⊆ strip h W := fun x hx => ⟨⟨hx.2, hx.1.2⟩, by
    show _ < height h x
    rw [hD2 x hx]
    norm_num⟩
  let v : C(strip h W, X) := (ContinuousMap.id X).restrict (strip h W)
  let j : C(D, strip h W) := ⟨Set.inclusion hDL, continuous_inclusion hDL⟩
  obtain ⟨e, he⟩ := hc
  have he0 : singularChainBoundary D (1 + 1) e = 0 :=
    singularChainPush_injective _ (f := (ContinuousMap.id X).restrict D) Subtype.val_injective (by
      rw [← singularChainBoundary_singularChainPush, map_zero]
      refine (congrArg (singularChainBoundary X (1 + 1)) he).trans ?_
      exact singularChainBoundary_singularChainBoundary _ _)
  -- the boundary of the upper part of the wall
  have hcr : singularChainPush (1 + 1) v
      (singularChainPush (1 + 1) j e - singularChainBoundary _ (2 + 1) c) =
        singularChainBoundary X (2 + 1) r := by
    rw [map_sub, ← singularChainPush_comp, ← hpush]
    refine (congrArg (· - _) he).trans ?_
    rw [map_add, add_sub_cancel_left]
  set r' := singularChainPush (1 + 1) j e - singularChainBoundary _ (2 + 1) c with hr'
  have hr'0 : r' ∈ singularChainsIn _ {x : strip h W | height h x < 0} (1 + 1) := by
    have h1 : singularChainPush (1 + 1) v r' ∈ singularChainsIn X (strip h W) (1 + 1) := ⟨r', rfl⟩
    have h2 : singularChainPush (1 + 1) v r' ∈
        singularChainsIn X {x | W x < 1 / 4 ∧ height h x < 0} (1 + 1) := by
      have h3 := singularChainBoundary_mem_singularChainsIn hr
      rw [hcr]
      exact h3
    exact mem_singularChainsIn_of_singularChainPush_mem (f := v) Subtype.val_injective
      (singularChainsIn_mono (show strip h W ∩ {x | W x < 1 / 4 ∧ height h x < 0} ⊆
        v '' {x : strip h W | height h x < 0} from fun x hx => ⟨⟨x, hx.1⟩, hx.2.2, rfl⟩) _
          (mem_singularChainsIn_inter h1 h2))
  have hcb : singularChainBoundary _ (2 + 1) c = singularChainPush (1 + 1) j e - r' :=
    (sub_sub_cancel _ _).symm
  -- the coordinates near the wall
  obtain ⟨R, hRc, hR⟩ := exists_fibreCoord h hι
  obtain ⟨Q, hQ⟩ : ∃ Q : C(strip h W, S), ∀ x, Q x = R (H (1, x)) :=
    ⟨⟨fun x => R (H (1, x)), hRc.comp_continuous (by fun_prop) fun x =>
      hw.push_mem_part hρ hY (Or.inr x.2.1.1) (Or.inr x.2.1.2) (Or.inr fun h0 => by
        have h1 : -(3 / 2) < 4 * coord 2 (shadow h x) - 2 := x.2.2
        rw [h0] at h1
        norm_num at h1)⟩, fun _ => rfl⟩
  have hw0 : singularChainBoundary S (1 + 1) (singularChainPush (1 + 1) (Q.comp j) e) = 0 := by
    rw [singularChainBoundary_singularChainPush, he0, map_zero]
  refine ⟨singularChainPush (1 + 1) (Q.comp j) e, ⟨by simp, ?_, fun y _ => ?_⟩, hw0, fun Φ hΦ => ?_⟩
  · rw [hw0]
    exact Submodule.zero_mem _
  · rw [singularChainPush_comp]
    refine hw.isLocalCycleAt_push_fibreCoord hρ hι (fun x hx => (hb x).1 hx) ho y hR hQ ha hloc
      (c := c) (r := s + r) ?_ ?_ (f := -r') ?_ (Submodule.neg_mem _ hr'0)
      (hcb.trans (sub_eq_add_neg _ _)) ?_
    · exact Submodule.add_mem _
        (singularChainsIn_mono (show (𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4} ⊆
          {x | W x < 1 / 4 ∧ height h x ≠ 0} from
            fun x hx => ⟨hx.2, height_ne_zero ((hb x).1 hx.1)⟩) _ hs)
        (singularChainsIn_mono (show {x | W x < 1 / 4 ∧ height h x < 0} ⊆
          {x | W x < 1 / 4 ∧ height h x ≠ 0} from fun x hx => ⟨hx.1, ne_of_lt hx.2⟩) _ hr)
    · rw [hd]
      abel
    · exact singularChainPush_mem_singularChainsIn_of_forall _ j (fun x => by
        show 0 < height h x
        rw [hD2 x x.2]
        norm_num) e
    · rw [singularChainBoundary_singularChainPush, he0, map_zero]
  · let F : C(I × D, X) := H.comp ((ContinuousMap.id I).prodMap ((ContinuousMap.id X).restrict D))
    have hFD : ∀ z, F z ∈ D := fun z => by
      obtain ⟨h1, h2⟩ := hw.push_mem_Ioo hρ z.2.2.2 z.2.2.1.2 z.1
      exact ⟨⟨(hb _).2 ((hw.shadow_push _ _).symm ▸ (hb _).1 z.2.2.1.1), h2⟩, h1⟩
    have key := linearCombination_singularChainPush_eq_of_homotopy_real F hFD hΦ he0
    rw [show homotopySlice F 0 = (ContinuousMap.id X).restrict D from
      ContinuousMap.ext fun x => hw.push_zero hρ x, show homotopySlice F 1 =
        (edge h).comp (Q.comp j) from ContinuousMap.ext fun x => ?_, singularChainPush_comp] at key
    · exact (congrArg (Finsupp.linearCombination ℤ Φ) he.symm).trans key.symm
    · show H (1, x) = edge h (Q (j x))
      obtain ⟨p, hp⟩ := hw.push_mem_range_edge hρ hY x.2.2 x.2.1.2 (hD1 x x.2)
      rw [hQ, show ((j x : strip h W) : X) = x from rfl, ← hp]
      exact congrArg (edge h) (hR (⟨vertex 2, vertex_mem 2⟩, p)).symm

/-- **The seam.**  A fundamental cycle of the manifold is the sum of a chain on the side of the
second vertex and a chain on that of the first one such that the part near the wall of the boundary
of the former has, as its own boundary, the values of a fundamental cycle of the surface. -/
theorem IsWall.exists_seam [Nonempty S] [CompactSpace X] (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hι : ∀ i, Injective (ι i))
    (hY : ∀ i, Y ⊆ range (ι i)) (hb : ∀ x, x ∈ (𝓡∂ 4).boundary X ↔ shadow h x ∈ vertices)
    (ho : ((planeOrientation.restrictOpens openTriangle).prod oS).Preserves o (inner h)) :
    ∃ (z a b : singularChain X (1 + 1 + (1 + 1))) (s c : singularChain X (1 + 1 + (1 + 1) - 1))
      (w : singularChain S (1 + 1)),
      Manifold.IsFundamentalCycle o z ∧ Manifold.IsFundamentalCycle oS w ∧
      singularChainBoundary S (1 + 1) w = 0 ∧ z = a + b ∧
      a ∈ singularChainsIn X {x | W x < 1 / 4} (1 + 1 + (1 + 1)) ∧
      b ∈ singularChainsIn X {x | 0 < W x} (1 + 1 + (1 + 1)) ∧
      s ∈ singularChainsIn X ((𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4}) (1 + 1 + (1 + 1) - 1) ∧
      c ∈ singularChainsIn X ({x | W x < 1 / 4} ∩ {x | 0 < W x}) (1 + 1 + (1 + 1) - 1) ∧
      singularChainBoundary X (1 + 1 + (1 + 1)) a = s + c ∧
      ∀ Φ : singularCochain X ℝ (1 + 1), IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1) Φ)
          ((𝓡∂ 4).boundary X ∩ {x | W x < 1 / 4} ∩ {x | 0 < W x}) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) (edge h) w) := by
  have hh : Continuous (height h) := continuous_height
  have hA : IsOpen {x | W x < 1 / 4} := isOpen_lt W.continuous continuous_const
  have hB : IsOpen {x | 0 < W x} := isOpen_lt continuous_const W.continuous
  have hU : IsOpen {x | -(3 / 2) < height h x} := isOpen_lt continuous_const hh
  have hU' : IsOpen {x | height h x < 0} := isOpen_lt hh continuous_const
  obtain ⟨z', hz'⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) o
  obtain ⟨z, hz, hsmall, -⟩ := Manifold.IsFundamentalCycle.exists_small (p := 3) (q := 0) hz'
    (𝒰 := {{x | W x < 1 / 4} ∩ {x | -(3 / 2) < height h x},
      {x | W x < 1 / 4} ∩ {x | height h x < 0}, {x | 0 < W x}}) (by
      rw [biUnion_insert, biUnion_pair, (hA.inter hU).interior_eq, (hA.inter hU').interior_eq,
        hB.interior_eq]
      refine eq_univ_of_forall fun x => ?_
      rcases lt_or_ge 0 (W x) with h1 | h1
      · exact Or.inr (Or.inr h1)
      have h2 : W x < 1 / 4 := h1.trans_lt (by norm_num)
      rcases lt_or_ge (height h x) 0 with h3 | h3
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inl ⟨h2, (by norm_num : -(3 / 2 : ℝ) < 0).trans_le h3⟩)
  obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := exists_eq_add_of_forall_mem_insert hsmall
  obtain ⟨a₂, ha₂, b, hb', rfl⟩ := exists_eq_add_of_forall_mem_pair hz₁
  have ha : a₁ + a₂ ∈ singularChainsIn X {x | W x < 1 / 4} (3 + (0 + 1)) := Submodule.add_mem _
    (singularChainsIn_mono inter_subset_left _ ha₁) (singularChainsIn_mono inter_subset_left _ ha₂)
  obtain ⟨s, hs, c, hc, hsc, -, hcS⟩ := exists_split_boundary hz.2.1 (add_assoc a₁ a₂ b).symm ha hb'
  have hloc : ∀ x, W x = 0 → height h x = 0 → Manifold.IsLocalCycleAt o (a₁ + a₂) x :=
      fun x hx hx' => by
    have hint : (𝓡∂ 4).IsInteriorPoint x :=
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h1 =>
        height_ne_zero ((hb x).1 h1) hx'
    refine Manifold.IsLocalCycleAt.of_homologousRel (hz.2.2 x hint) ⟨0, -b, Submodule.neg_mem _
      (singularChainsIn_mono (show {x | 0 < W x} ⊆ {x}ᶜ from fun y hy hyx => ?_) _ hb'), by
        rw [map_zero]; abel⟩
    rw [show y = x from hyx] at hy
    exact hy.ne' hx
  -- the upper and the lower part of the seam
  have hda₁ := singularChainBoundary_mem_singularChainsIn ha₁
  have hda₂ := singularChainBoundary_mem_singularChainsIn ha₂
  obtain ⟨c₁, hc₁, r, hr, rfl⟩ := Submodule.mem_sup.1 (mem_sup_inter_of_eq_add hc
    (Submodule.sub_mem _ (singularChainsIn_mono (T := {x | -(3 / 2) < height h x} ∪
      (𝓡∂ 4).boundary X) (fun x hx => Or.inl hx.2) _ hda₁)
      (singularChainsIn_mono (fun x hx => Or.inr hx.1) _ hs)) hda₂ (by
        rw [map_add] at hsc
        rw [sub_add_eq_add_sub, hsc, add_sub_cancel_left]))
  have hc₁' := singularChainsIn_mono (T := strip h W) (fun x hx => ⟨⟨hx.1.2, hx.1.1⟩,
    hx.2.elim id fun h1 => by
      have h2 := hw.shadow_eq_vertex_two hρ hx.1.2 hx.1.1 ((hb x).1 h1)
      show -(3 / 2) < height h x
      rw [height_eq_two h2]
      norm_num⟩) _ hc₁
  have hr' := singularChainsIn_mono (T := {x | W x < 1 / 4 ∧ height h x < 0})
    (fun x hx => ⟨hx.1.1, hx.2.2⟩) _ hr
  obtain ⟨c₂, rfl⟩ := hc₁'
  obtain ⟨w, hw, hw0, hΦ⟩ := hw.exists_isFundamentalCycle_of_seam (oS := oS) hρ hι hY hb ho ha hloc
    (c := c₂) (r := r) hs hr' hsc hcS
  exact ⟨_, _, b, s, _, w, hz, hw, hw0, (add_assoc a₁ a₂ b).symm, ha, hb', hs, hc, hsc, hΦ⟩

end FloerAnalysis.TripleManifold
