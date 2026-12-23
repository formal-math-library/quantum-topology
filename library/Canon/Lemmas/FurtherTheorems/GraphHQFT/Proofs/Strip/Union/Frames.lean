/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PasteMaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Patterns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Tiles

/-!
# Frames of disjoint unions

Two frames form one of the disjoint union of coloured surfaces, whose states are pairs.

## Main definitions

* `FurtherTheory.GraphHQFT.Frame.IsPart`: a frame is on a part of the surface another one.
* `FurtherTheory.GraphHQFT.Frame.IsPair`: a state of a disjoint union is a pair of states.

## Main results

* `FurtherTheory.GraphHQFT.Frame.exists_union`: two frames form one of the disjoint union.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open Function (Bijective Injective)
open FurtherTheorems.GraphHQFT (IsTile unitTile)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- An isomorphism onto a part of a surface carries tiles to tiles. -/
theorem MarkedSurface.IsoOnto.tile_comp {M L : MarkedSurface X x} {U : Set L.M} (i : M.IsoOnto L U)
    (a : Tiles M) (m : M.marks) :
    IsTile L.toPointedClosedManifold (L.sign (i.mark m)) (i.toFun ∘ a.tile m) ∧
      (i.toFun ∘ a.tile m) (1 / 2, 0) = i.mark m ∧ SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i.toFun ∘ a.tile m) (1 / 2, 0) ((0, 1) : ℝ × ℝ))
          (show EuclideanSpace ℝ (Fin 2) from (L.direction (i.mark m)).someVector) ∧
            Disjoint ((i.toFun ∘ a.tile m) '' unitTile) L.basepoints := by
  refine ⟨?_, congrArg i.toFun (a.tile_mark m), ?_, ?_⟩
  · rw [show L.sign (i.mark m) = M.sign m from i.sign_eq m]
    exact (a.isTile m).comp i.isLocalDiffeomorph.contMDiff i.injective i.isPreserving
  · obtain ⟨W, hW, hbW, hs, -⟩ := a.isTile m
    have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ W := hbW ⟨by norm_num, by norm_num⟩
    have hi := i.isLocalDiffeomorph.mdifferentiable (by simp)
    let D (y : M.M) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) i.toFun y
    let v : EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a.tile m) (1 / 2, 0) ((0, 1) : ℝ × ℝ)
    have e : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i.toFun ∘ a.tile m)
        (1 / 2, 0) ((0, 1) : ℝ × ℝ)) = D m v :=
      (congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A (0, 1))
        (mfderiv_comp (1 / 2, 0) (hi (a.tile m (1 / 2, 0)))
          ((hs.contMDiffAt (hW.mem_nhds hc)).mdifferentiableAt (by simp)))).trans
        (congrArg (D · v) (a.tile_mark m))
    have h₀ : D m (show EuclideanSpace ℝ (Fin 2) from (M.direction m).someVector) ≠ 0 := by
      let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        i.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (m : M.M)
      have hE : (E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = D m :=
        i.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (m : M.M)
      rw [← hE]
      exact fun h => (M.direction m).someVector_ne_zero (E.injective (h.trans (map_zero E).symm))
    rw [e]
    exact ((a.tile_direction m).map (D m).toLinearMap).trans (i.direction_eq m) fun h => (h₀ h).elim
  · rw [image_comp, disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ h
    exact disjoint_left.1 (a.tile_basepoints m) hn ((i.mem_basepoints n).1 h)

namespace ColouredSurface.DisjointUnion

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : ColouredSurface S φ} (D : M.DisjointUnion N L)

theorem toFun_ne (m : M.M) (n : N.M) : D.i.toFun m ≠ D.j.toFun n :=
  D.isCompl_range.disjoint.ne_of_mem ⟨m, rfl⟩ ⟨n, rfl⟩

theorem mem_or_mem (l : L.M) : (∃ m, D.i.toFun m = l) ∨ ∃ n, D.j.toFun n = l :=
  D.isCompl_range.codisjoint.top_le (mem_univ l)

theorem bijective_mark : Bijective (Sum.elim D.i.mark D.j.mark) := by
  refine ⟨Injective.sumElim
    (fun a b h => Subtype.ext (D.i.injective (congrArg Subtype.val h)))
    (fun a b h => Subtype.ext (D.j.injective (congrArg Subtype.val h)))
    fun a b h => D.toFun_ne _ _ (congrArg Subtype.val h), fun c => ?_⟩
  obtain ⟨m, h⟩ | ⟨m, h⟩ := D.mem_or_mem c
  exacts [⟨.inl ⟨m, (D.i.mem_marks m).1 (h ▸ c.2)⟩, Subtype.ext h⟩,
    ⟨.inr ⟨m, (D.j.mem_marks m).1 (h ▸ c.2)⟩, Subtype.ext h⟩]

theorem bijective_offMarks : Bijective (Sum.elim D.i.offMarks D.j.offMarks) := by
  refine ⟨Injective.sumElim
    (fun a b h => Subtype.ext (D.i.injective (congrArg Subtype.val h)))
    (fun a b h => Subtype.ext (D.j.injective (congrArg Subtype.val h)))
    fun a b h => D.toFun_ne _ _ (congrArg Subtype.val h), fun c => ?_⟩
  obtain ⟨m, h⟩ | ⟨m, h⟩ := D.mem_or_mem c
  exacts [⟨.inl ⟨m, fun hm => c.2 (h ▸ (D.i.mem_marks m).2 hm)⟩, Subtype.ext h⟩,
    ⟨.inr ⟨m, fun hm => c.2 (h ▸ (D.j.mem_marks m).2 hm)⟩, Subtype.ext h⟩]

/-- **Maps in the classes of two surfaces** form one in that of the disjoint union. -/
theorem exists_rep (g : M.mapClass.Rep) (g' : N.mapClass.Rep) : ∃ f : L.mapClass.Rep,
    (∀ m, f.1.1 (D.i.offMarks m) = g.1.1 m) ∧ ∀ n, f.1.1 (D.j.offMarks n) = g'.1.1 n := by
  have hi : Topology.IsClosedEmbedding D.i.toFun :=
    D.i.isLocalDiffeomorph.contMDiff.continuous.isClosedEmbedding D.i.injective
  have hj : Topology.IsClosedEmbedding D.j.toFun :=
    D.j.isLocalDiffeomorph.contMDiff.continuous.isClosedEmbedding D.j.injective
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep L.mapClass
  have h₀ := D.i.mapClass_comp
  have h₁ := D.j.mapClass_comp
  rw [← hf₀, ← g.2] at h₀
  rw [← hf₀, ← g'.2] at h₁
  obtain ⟨H₀⟩ := Quotient.exact h₀
  obtain ⟨H₁⟩ := Quotient.exact h₁
  obtain ⟨f, K, hK₀, hK₁⟩ := exists_paste hi hj D.isCompl_range.sup_eq_top (T := L.marksᶜ)
    (A' := M.marksᶜ) (B' := N.marksᶜ) (fun m h hm => h ((D.i.mem_marks m).2 hm))
    (fun m h hm => h ((D.j.mem_marks m).2 hm)) H₀.toHomotopy.toContinuousMap
    H₁.toHomotopy.toContinuousMap (fun _ m n h => (D.toFun_ne _ _ h).elim) (f := f₀.1)
    (fun m l h => (H₀.apply_zero m).trans (congrArg f₀.1 (Subtype.ext h.symm)))
    (fun m l h => (H₁.apply_zero m).trans (congrArg f₀.1 (Subtype.ext h.symm)))
  have hK : ∀ t (l : ↥L.marksᶜ), (l : L.M) ∈ L.basepoints → K (t, l) = f₀.1 l := by
    intro t l hl
    obtain ⟨m | m, rfl⟩ := D.bijective_offMarks.2 l
    · exact (hK₀ t m _ rfl).trans (H₀.eq_fst t ((D.i.mem_basepoints m).1 hl))
    · exact (hK₁ t m _ rfl).trans (H₁.eq_fst t ((D.j.mem_basepoints m).1 hl))
  have hf : f₀.1.HomotopicRel f (Subtype.val ⁻¹' L.basepoints) := ⟨⟨K, hK⟩⟩
  refine ⟨⟨⟨f, fun l hl => (K.apply_one l).symm.trans ((hK 1 l hl).trans (f₀.2 l hl))⟩,
    (Quotient.sound hf.symm).trans hf₀⟩, fun m => ?_, fun m => ?_⟩
  · exact (K.apply_one _).symm.trans ((hK₀ 1 m _ rfl).trans (H₀.apply_one m))
  · exact (K.apply_one _).symm.trans ((hK₁ 1 m _ rfl).trans (H₁.apply_one m))

/-- **Tiles on two surfaces** form tiles on the disjoint union. -/
theorem exists_tiles (a : Tiles M.toMarkedSurface) (b : Tiles N.toMarkedSurface) :
    ∃ f : Tiles L.toMarkedSurface, (∀ m q, f.tile (D.i.mark m) q = D.i.toFun (a.tile m q)) ∧
      ∀ m q, f.tile (D.j.mark m) q = D.j.toFun (b.tile m q) := by
  obtain ⟨τ, h₀, h₁⟩ := exists_pi_of_bijective D.bijective_mark (F := fun _ => ℝ × ℝ → L.M)
    (fun m => D.i.toFun ∘ a.tile m) fun m => D.j.toFun ∘ b.tile m
  have hc : ∀ c, (∃ m, D.i.mark m = c) ∨ ∃ m, D.j.mark m = c := fun c => by
    obtain ⟨m | m, h⟩ := D.bijective_mark.2 c
    exacts [.inl ⟨m, h⟩, .inr ⟨m, h⟩]
  have h : ∀ c, IsTile L.toPointedClosedManifold (L.sign c) (τ c) ∧
      τ c (1 / 2, 0) = c ∧ SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (τ c) (1 / 2, 0) ((0, 1) : ℝ × ℝ))
          (show EuclideanSpace ℝ (Fin 2) from (L.direction c).someVector) ∧
            Disjoint (τ c '' unitTile) L.basepoints := fun c => by
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := hc c
    exacts [h₀ m ▸ D.i.tile_comp a m, h₁ m ▸ D.j.tile_comp b m]
  refine ⟨⟨τ, fun c => (h c).1, fun c => (h c).2.1, fun c => (h c).2.2.1, fun c d hcd => ?_,
    fun c => (h c).2.2.2⟩, fun m q => congrFun (h₀ m) q, fun m q => congrFun (h₁ m) q⟩
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c <;> obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := hc d <;>
    simp only [h₀, h₁, image_comp]
  · exact (disjoint_image_iff D.i.injective).2 (a.tile_disjoint fun h => hcd (h ▸ rfl))
  · exact disjoint_left.2 fun _ ⟨m, _, h⟩ ⟨n, _, h'⟩ => D.toFun_ne m n (h.trans h'.symm)
  · exact disjoint_left.2 fun _ ⟨m, _, h⟩ ⟨n, _, h'⟩ => D.toFun_ne n m (h'.trans h.symm)
  · exact (disjoint_image_iff D.j.injective).2 (b.tile_disjoint fun h => hcd (h ▸ rfl))

end ColouredSurface.DisjointUnion

/-- Paths with the same points are homotopic to the inverses of paths with the same points. -/
theorem mk_eq_symm_of_apply {y y' : X} (h : y' = y) {A : Path y x} {B : Path x y} {A' : Path y' x}
    {B' : Path x y'} (hA : ∀ t, A' t = A t) (hB : ∀ t, B' t = B t)
    (H : Path.Homotopic.Quotient.mk A = (Path.Homotopic.Quotient.mk B).symm) :
    Path.Homotopic.Quotient.mk A' = (Path.Homotopic.Quotient.mk B').symm := by
  subst h
  obtain rfl : A' = A := Path.ext (funext hA)
  obtain rfl : B' = B := Path.ext (funext hB)
  exact H

/-- The degree of a path depends only on its image. -/
theorem holonomy_eq_of_apply (φ : FundamentalGroup.Concat X x ≃* G) {M M' : Type*}
    [TopologicalSpace M] [TopologicalSpace M'] {g : C(M, X)} {g' : C(M', X)} {u v : M} {u' v' : M'}
    {α : Path (g u) x} {β : Path (g v) x} {α' : Path (g' u') x} {β' : Path (g' v') x} {p : Path u v}
    {p' : Path u' v'} (hα : ∀ t, α t = α' t) (hβ : ∀ t, β t = β' t)
    (hp : ∀ t, g (p t) = g' (p' t)) : holonomy φ g α β p = holonomy φ g' α' β' p' := by
  refine congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply, hα, hβ, hp]

namespace Frame

variable [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : ColouredSurface S φ} {U : Set L.M}

/-- The choices of a frame at a marked point. -/
structure MarkChoice (T : Tiles L.toMarkedSurface) {g : L.mapClass.Rep} (P : ∀ q, Path (g.1.1 q) x)
    (c : L.marks) where
  point : L.Point
  track : L.Track point c
  object : γ.GCentre
  objectIso : L.colour track ≅ object
  way : Path.Homotopic.Quotient point.1 (T.front c)
  leads : T.Leads way track
  path_front : Path.Homotopic.Quotient.mk (P (T.front c)) =
    ((way.map g.1.1).cast (g.1.2 _ point.2).symm rfl).symm

/-- The choices at a marked point are carried to its image. -/
theorem exists_markChoice (a : Frame M) (i : M.IsoOnto L U) {T : Tiles L.toMarkedSurface}
    (hT : ∀ m q, T.tile (i.mark m) q = i.toFun (a.tile m q)) {g : L.mapClass.Rep}
    (hg : ∀ m, g.1.1 (i.offMarks m) = a.map.1.1 m) {P : ∀ q, Path (g.1.1 q) x}
    (hP : ∀ m t, P (i.offMarks m) t = a.path m t) (m : M.marks) :
    ∃ d : MarkChoice T P (i.mark m), d.object = a.object m ∧
      (⟨_, d.track⟩ : Σ p, L.Track p (i.mark m)) = ⟨_, i.track (a.track m)⟩ ∧
        ∃ e e', a.objectIso m =
          i.colourIso (a.track m) _ rfl ≪≫ eqToIso e ≪≫ d.objectIso ≪≫ eqToIso e' := by
  obtain ⟨δ, δ', h₁, h₂, h₃, h₄⟩ := a.leads m
  have hF : T.front (i.mark m) = i.offMarks (a.front m) := Subtype.ext (hT m _)
  have h := a.path_front m
  rw [← h₁] at h
  exact ⟨{ point := i.point (a.point m)
           track := i.track (a.track m)
           object := a.object m
           objectIso := (i.colourIso (a.track m) _ rfl).symm ≪≫ a.objectIso m
           way := .mk ((δ.map i.offMarks.continuous).cast rfl hF)
           leads := ⟨_, i.arrival δ', rfl, congrArg i.track h₂,
             fun t ht => congrArg i.toFun (h₃ t ht),
             fun t ht => (congrArg i.toFun (h₄ t ht)).trans (hT m _).symm⟩
           path_front := mk_eq_symm_of_apply ((congrArg g.1.1 hF).trans (hg _))
             (fun t => (congrArg (fun q => P q t) hF).trans (hP _ t)) (fun _ => hg _) h },
    rfl, rfl, rfl, rfl, by simp⟩

/-- **The frame `f` of `L` is the frame `a` on the part `M`** of `L`. -/
structure IsPart (i : M.IsoOnto L U) (a : Frame M) (f : Frame L) : Prop where
  tile_eq : ∀ m q, f.tile (i.mark m) q = i.toFun (a.tile m q)
  map_eq : ∀ m, f.map.1.1 (i.offMarks m) = a.map.1.1 m
  path_eq : ∀ m t, f.path (i.offMarks m) t = a.path m t
  track_eq : ∀ m, (⟨_, f.track (i.mark m)⟩ : Σ p, L.Track p (i.mark m)) =
    ⟨_, i.track (a.track m)⟩
  objectIso_eq : ∀ m, ∃ e e', a.objectIso m =
    i.colourIso (a.track m) _ rfl ≪≫ eqToIso e ≪≫ f.objectIso (i.mark m) ≪≫ eqToIso e'
  tri_side : ∀ m o q, f.tri (f.side (i.mark m, o)).1 q = i.toFun (a.tri (a.side (m, o)).1 q)
  side_snd : ∀ m o, (f.side (i.mark m, o)).2 = (a.side (m, o)).2

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [RightRigidCategory γ.GCentre] {R : Reps k γ}

/-- **The state `r` of a disjoint union is the pair `(s, t)`** of states of both parts. -/
structure IsPair (D : M.DisjointUnion N L) {a : Frame M} {b : Frame N} {f : Frame L} (s : a.State R)
    (t : b.State R) (r : f.State R) : Prop where
  isUnion : FurtherTheorems.GraphHQFT.Colouring.IsUnion D.i.toFun D.j.toFun s.1 t.1 r.1
  left : ∀ m, (r.2 (D.i.mark m) : ℕ) = s.2 m
  right : ∀ m, (r.2 (D.j.mark m) : ℕ) = t.2 m

/-- **Two frames form one of the disjoint union**, whose states are the pairs of states. -/
theorem exists_union (D : M.DisjointUnion N L) (a : Frame M) (b : Frame N) :
    ∃ f : Frame L, a.IsPart D.i f ∧ b.IsPart D.j f ∧ ∀ R : Reps k γ,
      ∃ e : f.State R ≃ a.State R × b.State R, ∀ r, IsPair D (e r).1 (e r).2 r := by
  obtain ⟨T, hT₀, hT₁⟩ := D.exists_tiles a.toTiles b.toTiles
  obtain ⟨g, hg₀, hg₁⟩ := D.exists_rep a.map b.map
  obtain ⟨P, hP₀, hP₁⟩ := exists_pi_of_bijective D.bijective_offMarks
    (F := fun q => Path (g.1.1 q) x) (fun m => (a.path m).cast (hg₀ m) rfl)
    fun m => (b.path m).cast (hg₁ m) rfl
  replace hP₀ : ∀ m t, P (D.i.offMarks m) t = a.path m t := fun m t => by rw [hP₀]; rfl
  replace hP₁ : ∀ m t, P (D.j.offMarks m) t = b.path m t := fun m t => by rw [hP₁]; rfl
  obtain ⟨side, hs₀, hs₁⟩ := exists_pi_of_bijective D.bijective_mark
    (F := fun _ => Bool → (a.Tri ⊕ b.Tri) × Fin 3)
    (fun m o => Prod.map .inl id (a.side (m, o))) fun m o => Prod.map .inr id (b.side (m, o))
  choose d₀ hd₀ using a.exists_markChoice D.i hT₀ hg₀ hP₀
  choose d₁ hd₁ using b.exists_markChoice D.j hT₁ hg₁ hP₁
  obtain ⟨d, h₀, h₁⟩ := exists_pi_of_bijective D.bijective_mark d₀ d₁
  have hd₀ := fun m => by
    have h := hd₀ m
    rw [← h₀ m] at h
    exact h
  have hd₁ := fun m => by
    have h := hd₁ m
    rw [← h₁ m] at h
    exact h
  let i : C(M.M, L.M) := ⟨D.i.toFun, D.i.isLocalDiffeomorph.contMDiff.continuous⟩
  let j : C(N.M, L.M) := ⟨D.j.toFun, D.j.isLocalDiffeomorph.contMDiff.continuous⟩
  let f : Frame L :=
    { toTiles := T
      map := g
      Tri := a.Tri ⊕ b.Tri
      finite := inferInstance
      tri := Sum.elim (fun t => i.comp (a.tri t)) fun t => j.comp (b.tri t)
      positive := Sum.elim a.positive b.positive
      mate := fun z => z.1.elim (fun t => (a.mate (t, z.2)).map (Prod.map .inl id))
        fun t => (b.mate (t, z.2)).map (Prod.map .inr id)
      side := fun z => side z.1 z.2
      isRimPattern := IsRimPattern.union D.i.injective D.j.injective D.isCompl_range
        D.bijective_mark a.isRimPattern b.isRimPattern hT₀ hT₁ D.i.sign_eq D.j.sign_eq
        (fun m κ => congrFun (hs₀ m) κ) fun m κ => congrFun (hs₁ m) κ
      path := P
      point := fun c => (d c).point
      track := fun c => (d c).track
      object := fun c => (d c).object
      objectIso := fun c => (d c).objectIso
      way := fun c => (d c).way
      leads := fun c => (d c).leads
      path_front := fun c => (d c).path_front }
  refine ⟨f, ⟨hT₀, hg₀, hP₀, fun m => ?_, fun m => ?_, fun m o q => ?_, fun m o => ?_⟩,
    ⟨hT₁, hg₁, hP₁, fun m => ?_, fun m => ?_, fun m o q => ?_, fun m o => ?_⟩, fun R => ?_⟩
  · exact (hd₀ m).2.1
  · exact (hd₀ m).2.2
  · show f.tri (side (D.i.mark m) o).1 q = _
    rw [hs₀]
    rfl
  · show (side (D.i.mark m) o).2 = _
    rw [hs₀]
    rfl
  · exact (hd₁ m).2.1
  · exact (hd₁ m).2.2
  · show f.tri (side (D.j.mark m) o).1 q = _
    rw [hs₁]
    rfl
  · show (side (D.j.mark m) o).2 = _
    rw [hs₁]
    rfl
  · have hq₀ : ∀ t m, f.degree (.inl t) m = a.degree t m := fun t m =>
      holonomy_eq_of_apply φ (hP₀ (a.off t _)) (hP₀ (a.off t _))
        fun s => hg₀ (a.off t (TetraSystem.edgeCurve _ _ s))
    have hq₁ : ∀ t m, f.degree (.inr t) m = b.degree t m := fun t m =>
      holonomy_eq_of_apply φ (hP₁ (b.off t _)) (hP₁ (b.off t _))
        fun s => hg₁ (b.off t (TetraSystem.edgeCurve _ _ s))
    let E := FurtherTheorems.GraphHQFT.Colouring.sumEquiv (R := R) (f := f.tri) D.i.injective
      D.j.injective D.isCompl_range.disjoint (fun _ _ => rfl) (fun _ _ => rfl) hq₀ hq₁
    have hb₀ : ∀ c m o, f.beside c (D.i.mark m) o = a.beside (E c).1 m o := fun c m o => by
      show (let e := side (D.i.mark m) (o != L.sign (D.i.mark m)); R.obj (c.label e.1 e.2)) = _
      rw [hs₀, show L.sign (D.i.mark m) = M.sign m from D.i.sign_eq m]
      rfl
    have hb₁ : ∀ c m o, f.beside c (D.j.mark m) o = b.beside (E c).2 m o := fun c m o => by
      show (let e := side (D.j.mark m) (o != L.sign (D.j.mark m)); R.obj (c.label e.1 e.2)) = _
      rw [hs₁, show L.sign (D.j.mark m) = N.sign m from D.j.sign_eq m]
      rfl
    have key : ∀ {X X' Y Y' : C} {Z Z' : γ.GCentre} {s s' : Bool}, X = X' → Y = Y' → Z = Z' →
        s = s' → Module.finrank k (X ⟶ (signed s Z).1 ⊗ Y) =
          Module.finrank k (X' ⟶ (signed s' Z').1 ⊗ Y') := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
      rfl
    have hr₀ : ∀ c m, f.rank c (D.i.mark m) = a.rank (E c).1 m := fun c m =>
      key (hb₀ c m true) (hb₀ c m false) (hd₀ m).1 (D.i.sign_eq m)
    have hr₁ : ∀ c m, f.rank c (D.j.mark m) = b.rank (E c).2 m := fun c m =>
      key (hb₁ c m true) (hb₁ c m false) (hd₁ m).1 (D.j.sign_eq m)
    let F (r : f.State R) : a.State R × b.State R :=
      (⟨(E r.1).1, fun m => (r.2 (D.i.mark m)).cast (hr₀ r.1 m)⟩,
        ⟨(E r.1).2, fun m => (r.2 (D.j.mark m)).cast (hr₁ r.1 m)⟩)
    refine ⟨.ofBijective F ⟨?_, ?_⟩, fun r => ⟨?_, fun m => rfl, fun m => rfl⟩⟩
    · rintro ⟨c, s⟩ ⟨c', s'⟩ h
      obtain rfl : c = c' := E.injective
        (Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h))
      simp only [F, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      refine congrArg (Sigma.mk c) (funext fun m => ?_)
      obtain ⟨m | m, rfl⟩ := D.bijective_mark.2 m
      exacts [Fin.cast_injective _ (congrFun h.1 m), Fin.cast_injective _ (congrFun h.2 m)]
    · rintro ⟨⟨c₀, s₀⟩, ⟨c₁, s₁⟩⟩
      obtain ⟨c, hc⟩ := E.surjective (c₀, c₁)
      obtain rfl : (E c).1 = c₀ := congrArg Prod.fst hc
      obtain rfl : (E c).2 = c₁ := congrArg Prod.snd hc
      obtain ⟨s, hs, hs'⟩ := exists_pi_of_bijective D.bijective_mark
        (F := fun m => Fin (f.rank c m)) (fun m => (s₀ m).cast (hr₀ c m).symm)
        fun m => (s₁ m).cast (hr₁ c m).symm
      exact ⟨⟨c, s⟩, Prod.ext
        (congrArg (Sigma.mk _) (funext fun m => congrArg (Fin.cast (hr₀ c m)) (hs m)))
        (congrArg (Sigma.mk _) (funext fun m => congrArg (Fin.cast (hr₁ c m)) (hs' m)))⟩
    · exact FurtherTheorems.GraphHQFT.Colouring.isUnion_sumEquiv D.i.injective D.j.injective
        D.isCompl_range.disjoint (fun _ _ => rfl) (fun _ _ => rfl) hq₀ hq₁ r.1

end Frame

end FurtherTheory.GraphHQFT

end
