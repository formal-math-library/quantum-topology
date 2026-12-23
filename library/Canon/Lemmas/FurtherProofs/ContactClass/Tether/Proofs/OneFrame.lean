/-
Lemmas only: two vertices that follow one frame are related by small moves off its tether.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.HasGuards
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.TetherShrinks
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.Chain

/-!
# Vertices that follow one frame

Let the circles of two vertices on one Heegaard surface follow one frame that shrinks to the
basepoint.  A relation between vertices which follows the small moves of the second systems beside
each first one, and of the first systems beside each second one, off the tethers of the frame,
relates them.

## Main definitions

* `FurtherProofs.ContactClass.LeadsTo A R a b a' b'`: all vertices over two pairs are related.

## Main results

* `FurtherProofs.ContactClass.Follows.disjoint_tether`: curves off the tether.
* `FurtherProofs.ContactClass.rel_of_followsFreely`: the two vertices.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3 Metric
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality.OneSurface
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FloerTheory

section Tether

variable {S : Type*} [TopologicalSpace S] {κ : Type*} {Z B : Set S}
  {Ψ : κ → OpenPartialHomeomorph S ℂ} {ζ ζ' : ℂ}

/-- A set that follows the frame in the other direction misses the tether. -/
theorem Follows.disjoint_tether (h : Follows Z Ψ ζ' B) (hζ : ζ' = I * ζ ∨ ζ = I * ζ') :
    Disjoint (tether Z Ψ ζ) B := by
  refine disjoint_union_left.2 ⟨h.disjoint, disjoint_left.2 ?_⟩
  rintro _ ⟨j, t, y, ht, hy, rfl⟩
  obtain ⟨r, g, hr, -, hg⟩ := h.exists_isGraphOn j
  exact hg.notMem hζ hr.le ht hy

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- The tether of a frame is closed. -/
theorem IsFrame.isClosed_tether [Finite κ] (hF : IsFrame Z Ψ) (hζ : ‖ζ‖ = 1) :
    IsClosed (tether Z Ψ ζ) := by
  have h : {p | ∃ j, ∃ t y : ℝ, |t| = 1 / 2 ∧ |y| ≤ 1 / 2 ∧ (Ψ j).symm (ζ * (t + y * I)) = p} =
      ⋃ j, (Ψ j).symm '' ((fun q : ℝ × ℝ => ζ * (q.1 + q.2 * I)) ''
        (sphere 0 (1 / 2) ×ˢ closedBall 0 (1 / 2))) := by
    ext p
    simp [and_assoc]
  refine hF.isClosed.union (h ▸ isClosed_iUnion_of_finite fun j =>
    (IsCompact.image_of_continuousOn (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image
      (by fun_prop)) ((Ψ j).continuousOn_symm.mono ?_)).isClosed)
  rw [(hF.isWindow j).target_eq]
  rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs] at h1
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
  exact mem_ball_of_abs_le hζ (h1.le.trans (by norm_num)) (h2.trans (by norm_num))

end Tether

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

/-- The relation `R` leads from every vertex over the pair `(a, b)` of systems on the surface of the
stage `A` to every vertex over the pair `(a', b')`. -/
def LeadsTo {f : Flavour} (A : Stage X.toClosed)
    (R : FloerVertex X f s → FloerVertex X f s → Prop)
    (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface) : Prop :=
  ∀ (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b') (n n' : FloerVertex X f s),
    g.stage.IsOver n.diagram → g'.stage.IsOver n'.diagram → R n n'

/-- **Vertices that follow one frame** are related. -/
theorem rel_of_followsFreely [Finite κ]
    {R : FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop}
    (htrans : ∀ {n₁ n₂ n₃}, R n₁ n₂ → R n₂ n₃ → R n₁ n₃) {n n' : FloerVertex X Flavour.hat s}
    (hg : 0 < n.diagram.genus) (hb : n'.diagram.lowerBody = n.diagram.lowerBody)
    {Z : Set n.diagram.Surface} {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}
    (hΨ : IsFrame Z Ψ) (hd : ∀ j, BP.IsDisc (Ψ j).symm (ball 0 1)) (hZ : n.diagram.basepoint ∈ Z)
    (hs : ShrinksTo Z {n.diagram.basepoint})
    (hc : ∀ j, Z ∩ square (Ψ j) ⊆ {corner (Ψ j) 1, corner (Ψ j) (-1)})
    (hp : Pairwise fun j k => Disjoint (square (Ψ j)) (square (Ψ k)))
    (h₁ : FollowsFreely Z Ψ 1 (range fun i => range (n.diagram.lower i)))
    (h₂ : FollowsFreely Z Ψ I (range fun i => range (n.diagram.upper i)))
    (h₁' : FollowsFreely Z Ψ 1 (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.lower i)))
    (h₂' : FollowsFreely Z Ψ I (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.upper i)))
    (hupper : ∀ a, IsSystem (range (n.stage hg).diagram.w) a →
      (n.stage hg).BoundsIn (closure (n.stage hg).side) a →
      FollowsFreely Z Ψ 1 (range fun i => range (a i)) →
      FollowsMoves (tether Z Ψ 1) a (fun c => IsSystem (range (n.stage hg).diagram.w) c ∧
        (n.stage hg).BoundsIn (n.stage hg).sideᶜ c)
        (IsGuard X.orientation Flavour.hat s (n.stage hg) a)
        fun b c => LeadsTo (n.stage hg) R a b a c)
    (hlower : ∀ b, IsSystem (range (n.stage hg).diagram.w) b →
      (n.stage hg).BoundsIn (n.stage hg).sideᶜ b →
      FollowsFreely Z Ψ I (range fun i => range (b i)) →
      FollowsMoves (tether Z Ψ I) b (fun c => IsSystem (range (n.stage hg).diagram.w) c ∧
        (n.stage hg).BoundsIn (closure (n.stage hg).side) c)
        (fun c => IsGuard X.orientation Flavour.hat s (n.stage hg) c b)
        fun a c => LeadsTo (n.stage hg) R a b c b) : R n n' := by
  have hover := n.isOver_stage hg
  have hside := hover.isSide
  have hH : closure (n.stage hg).side = n.diagram.lowerBody := hover.lowerBody_eq.symm
  have hw : (n.stage hg).map '' range (n.stage hg).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, n.inclusion_basepoint]
  have hup := (upperBody_eq_of_lowerBody_eq hb).trans hover.upperBody_eq
  obtain ⟨c, φ, hφ, g'⟩ := exists_isSystemPair (n.stage hg) hw n'
    (genus_eq_of_lowerBody_eq hb ▸ hg) hup
  have g := (n.stage hg).isSystemPair_self
  have o : g.stage.IsOver n.diagram := ⟨hover.1, hover.2, hover.3, hover.4, hover.5⟩
  have hr : ∀ u : Fin (n'.diagram.genus + 1 - 1) → Circle → n'.diagram.Surface,
      (range fun i => range (n'.diagram.inclusion ∘ u i)) =
        range fun i => range ((n.stage hg).map ∘ φ ∘ u (Fin.cast c i)) := fun u => by
    simp only [← comp_assoc, hφ]
    exact ((finCongr c).surjective.range_comp fun i => range (n'.diagram.inclusion ∘ u i)).symm
  have o' : g'.stage.IsOver n'.diagram := ⟨hb.trans hover.lowerBody_eq, hup, hr _, hr _,
    hw.trans (congrArg _ n'.inclusion_basepoint.symm)⟩
  -- the circles of both vertices follow the frame
  have hinj : Injective n.diagram.inclusion :=
    n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hpre : ∀ u : Fin (n'.diagram.genus + 1 - 1) → Circle → n'.diagram.Surface,
      (range fun i => n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ u i)) =
        range fun i => range (φ ∘ u (Fin.cast c i)) := fun u => by
    rw [← hφ]
    refine ((finCongr c).surjective.range_comp _).symm.trans (congrArg range (funext fun i => ?_))
    rw [comp_apply, comp_assoc, range_comp]
    exact hinj.preimage_image _
  have hmem : ∀ {ζ : ℂ} {u : Fin (n.stage hg).diagram.d → Circle → n.diagram.Surface},
      curves (n.stage hg) u ∈ following n.diagram Z Ψ ζ ↔
        FollowsFreely Z Ψ ζ (range fun i => range (u i)) := fun {ζ u} => by
    have h : (preimage n.diagram.inclusion ∘ fun i => range ((n.stage hg).map ∘ u i)) =
        fun i => range (u i) := funext fun i =>
      (congrArg _ (range_comp _ _)).trans (hinj.preimage_image _)
    rw [← h, range_comp]
    rfl
  rw [hpre] at h₁' h₂'
  -- an upper system wound round both lower ones
  obtain ⟨β, hβf, hβ, hiso, -, hβw⟩ := hasWoundSystems_following (A := n.stage hg) (s := s)
    (ζ' := 1) hg hside hH hw hΨ hZ Complex.norm_I (finite_range _) subset_rfl g.upper (hmem.2 h₂)
    (α := ![(n.stage hg).diagram.lower, fun i => φ ∘ n'.diagram.lower (Fin.cast c i)]) (fun k => by
      fin_cases k
      exacts [⟨g.lower, .inr (hmem.2 h₁)⟩, ⟨g'.lower, .inr (hmem.2 h₁')⟩]) (P := ∅) finite_empty
  replace hβf := hmem.1 hβf
  have hβB := g.upper_bounds.of_isotopy (fun x _ => ((n.stage hg).map_mem x).2) hiso
  let g₁ : (n.stage hg).IsSystemPair (n.stage hg).diagram.lower β :=
    ⟨rfl, g.lower, hβ, hβw.crosses _ ⟨0, rfl⟩, g.lower_bounds, hβB⟩
  let g₂ : (n.stage hg).IsSystemPair (fun i => φ ∘ n'.diagram.lower (Fin.cast c i)) β :=
    ⟨rfl, g'.lower, hβ, hβw.crosses _ ⟨1, rfl⟩, g'.lower_bounds, hβB⟩
  have s₁ : g₁.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible _ ⟨0, rfl⟩).1, fun m => (hβw.strong _ ⟨0, rfl⟩ m).1⟩
  have s₂ : g₂.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible _ ⟨1, rfl⟩).1, fun m => (hβw.strong _ ⟨1, rfl⟩ m).1⟩
  obtain ⟨n₁, o₁, -⟩ := g₁.stage.exists_vertex_over s₁ hw .hat GenericPaths.nonempty_genericPaths
  obtain ⟨n₂, o₂, -⟩ := g₂.stage.exists_vertex_over s₂ hw .hat GenericPaths.nonempty_genericPaths
  -- changes of one of the two systems
  have hwZ : range (n.stage hg).diagram.w ⊆ Z := by
    rintro _ ⟨_, rfl⟩
    exact hZ
  have hZw : {n.diagram.basepoint} = range (n.stage hg).diagram.w := (range_const (ι := Fin 1)).symm
  have hshrink : ∀ {ζ : ℂ}, ζ = 1 ∨ ζ = I →
      ShrinksTo (tether Z Ψ ζ) (range (n.stage hg).diagram.w) := fun hζ =>
    hZw ▸ (hΨ.shrinksTo_tether hd hc hp hζ).trans hs subset_union_left
  have hoff : ∀ {ζ ζ' : ℂ} {u : Fin (n.stage hg).diagram.d → Circle → n.diagram.Surface},
      ζ' = I * ζ ∨ ζ = I * ζ' → FollowsFreely Z Ψ ζ' (range fun i => range (u i)) →
        Disjoint (tether Z Ψ ζ) (circleSet u) := fun h hu => by
    have h' := hu.toFollows.disjoint_tether h
    rwa [sUnion_range] at h'
  have : CompactSpace n.diagram.Surface := (n.stage hg).diagram.isOfType.compactSpace
  have upper : ∀ {a b b' : Fin (n.stage hg).diagram.d → Circle → n.diagram.Surface}
      (g : (n.stage hg).IsSystemPair a b) (g' : (n.stage hg).IsSystemPair a b'),
      FollowsFreely Z Ψ 1 (range fun i => range (a i)) →
      FollowsFreely Z Ψ I (range fun i => range (b i)) →
      FollowsFreely Z Ψ I (range fun i => range (b' i)) →
      g.stage.IsAdmissibleFor X.orientation Flavour.hat s →
      g'.stage.IsAdmissibleFor X.orientation Flavour.hat s → LeadsTo (n.stage hg) R a b a b' :=
    fun g g' ha hb hb' hadm hadm' =>
      (hupper _ g.lower g.lower_bounds ha).of_systemsJoined
        (hasGuards_upper hside Flavour.hat X.orientation s g.lower g.lower_bounds hΨ hwZ (.inl rfl)
          ha) (hwZ.trans subset_union_left) (hΨ.isClosed_tether norm_one) (hshrink (.inl rfl))
        g.lower.isSmoothEmbedding g.lower.disjoint
        ⟨⟨g.upper, g.upper_bounds⟩, g.crosses, hoff (.inl (mul_one I).symm) hb,
          exists_isGuard g hadm⟩
        ⟨⟨g'.upper, g'.upper_bounds⟩, g'.crosses, hoff (.inl (mul_one I).symm) hb',
          exists_isGuard g' hadm'⟩
        (systemsJoined_of_boundsIn hside g.upper g'.upper (.inr ⟨g.upper_bounds, g'.upper_bounds⟩))
  have lower : ∀ {a a' b : Fin (n.stage hg).diagram.d → Circle → n.diagram.Surface}
      (g : (n.stage hg).IsSystemPair a b) (g' : (n.stage hg).IsSystemPair a' b),
      FollowsFreely Z Ψ 1 (range fun i => range (a i)) →
      FollowsFreely Z Ψ 1 (range fun i => range (a' i)) →
      FollowsFreely Z Ψ I (range fun i => range (b i)) →
      g.stage.IsAdmissibleFor X.orientation Flavour.hat s →
      g'.stage.IsAdmissibleFor X.orientation Flavour.hat s → LeadsTo (n.stage hg) R a b a' b :=
    fun g g' ha ha' hb hadm hadm' =>
      (hlower _ g.upper g.upper_bounds hb).of_systemsJoined
        (hasGuards_lower hside Flavour.hat X.orientation s g.upper g.upper_bounds hΨ hwZ (.inr rfl)
          hb) (hwZ.trans subset_union_left) (hΨ.isClosed_tether Complex.norm_I) (hshrink (.inr rfl))
        g.upper.isSmoothEmbedding g.upper.disjoint
        ⟨⟨g.lower, g.lower_bounds⟩, crosses_symm g.crosses, hoff (.inr (mul_one I).symm) ha,
          exists_isGuard g hadm⟩
        ⟨⟨g'.lower, g'.lower_bounds⟩, crosses_symm g'.crosses, hoff (.inr (mul_one I).symm) ha',
          exists_isGuard g' hadm'⟩
        (systemsJoined_of_boundsIn hside g.lower g'.lower (.inl ⟨g.lower_bounds, g'.lower_bounds⟩))
  exact htrans (upper g g₁ h₁ h₂ hβf (o.stage_isAdmissibleFor hside) (s₁.isAdmissibleFor _) g g₁ n
    n₁ o o₁) (htrans (lower g₁ g₂ h₁ h₁' hβf (s₁.isAdmissibleFor _) (s₂.isAdmissibleFor _) g₁ g₂ n₁
      n₂ o₁ o₂) (upper g₂ g' h₁' hβf h₂' (s₂.isAdmissibleFor _) (o'.stage_isAdmissibleFor hside) g₂
        g' n₂ n' o₂ o'))

end FurtherProofs.ContactClass

end
