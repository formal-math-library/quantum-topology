/-
The inverse of an isomorphism of coloured surfaces.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sum

/-!
# Isomorphic coloured surfaces

## Main results

* `FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto.symm`: the inverse of an isomorphism.
* `FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto.exists_toFun_eq_iff`: the diffeomorphisms which are
  isomorphisms of marked surfaces.
* `FurtherTheory.GraphHQFT.ColouredSurface.isomorphic_equivalence`: isomorphism is an equivalence
  relation of coloured surfaces.
-/

open Set Function CategoryTheory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface.IsoOnto

variable {M N : MarkedSurface X x} (f : M.IsoOnto N univ)

/-- The diffeomorphism of the surfaces. -/
def toDiffeomorph : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.M :=
  f.isLocalDiffeomorph.diffeomorphOfBijective ⟨f.injective, range_eq_univ.1 f.range_eq⟩

theorem toDiffeomorph_apply (m : M.M) : f.toDiffeomorph m = f.toFun m :=
  rfl

theorem toFun_symm (n : N.M) : f.toFun (f.toDiffeomorph.symm n) = n :=
  f.toDiffeomorph.apply_symm_apply n

/-- The inverse isomorphism. -/
def symm : N.IsoOnto M univ where
  toFun := f.toDiffeomorph.symm
  isLocalDiffeomorph := f.toDiffeomorph.symm.isLocalDiffeomorph
  injective := f.toDiffeomorph.symm.injective
  range_eq := f.toDiffeomorph.symm.surjective.range_eq
  isPreserving := f.isPreserving.symm (by simp) f.toDiffeomorph
  mem_basepoints n := by rw [← f.mem_basepoints, f.toFun_symm]
  mem_marks n := by rw [← f.mem_marks, f.toFun_symm]
  direction_eq a := by
    let ψ := f.toDiffeomorph
    obtain ⟨b, rfl⟩ : ∃ b, f.mark b = a := ⟨⟨ψ.symm a, by
      rw [← f.mem_marks, f.toFun_symm]
      exact a.2⟩, Subtype.ext (f.toFun_symm a)⟩
    have hc : ψ.symm ∘ f.toFun = id := funext ψ.symm_apply_apply
    have hd := mfderiv_comp (b : M.M) (ψ.symm.mdifferentiable (by simp) (f.toFun b))
      (f.isLocalDiffeomorph.mdifferentiable (by simp) b)
    rw [hc, mfderiv_id] at hd
    have h := (f.direction_eq b).symm.map (mfderiv (𝓡 2) (𝓡 2) ψ.symm (f.toFun b)).toLinearMap
    have h' : mfderiv (𝓡 2) (𝓡 2) ψ.symm (f.toFun b)
        (mfderiv (𝓡 2) (𝓡 2) f.toFun (b : M.M) (M.direction b).someVector) =
          (M.direction b).someVector := (DFunLike.congr_fun hd (M.direction b).someVector).symm
    have key := h' ▸ h
    have e : b = ⟨ψ.symm (f.toFun b), (congrArg (· ∈ M.marks) (ψ.symm_apply_apply b)).mpr b.2⟩ :=
      Subtype.ext (ψ.symm_apply_apply b).symm
    exact (congrArg (fun c : M.marks => SameRay ℝ
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 2) (𝓡 2) ψ.symm (f.toFun b)
        (N.direction (f.mark b)).someVector)
      (show EuclideanSpace ℝ (Fin 2) from (M.direction c).someVector)) e).mp key
  sign_eq a := by
    rw [← f.sign_eq]
    exact congrArg N.sign (Subtype.ext (f.toFun_symm a))
  mapClass_comp := by
    rw [← f.mapClass_comp]
    obtain ⟨g, hg⟩ := Quotient.exists_rep N.mapClass
    rw [← hg]
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun n =>
      congrArg g.1 (Subtype.ext (f.toFun_symm n))))

theorem eq_refl_of_toFun {g : N.IsoOnto N univ} (h : g.toFun = id) : g = .refl N rfl := by
  obtain ⟨g, _⟩ := g
  obtain rfl : g = id := h
  rfl

theorem symm_trans_self (h) : f.symm.trans f h = .refl N rfl :=
  eq_refl_of_toFun (funext f.toFun_symm)

/-- A diffeomorphism is an isomorphism of marked surfaces exactly if it preserves the orientation,
carries the base points onto the base points and the marked points onto the marked points with their
tangent directions and signs, and `g = g' f` for the classes of the maps to `X`. -/
theorem exists_toFun_eq_iff (φ : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.M) :
    (∃ f : M.IsoOnto N univ, f.toFun = φ) ↔
      M.orientation.IsPreserving N.orientation φ ∧ φ '' M.basepoints = N.basepoints ∧
      φ '' M.marks = N.marks ∧
      (∀ (a : M.marks) (b : N.marks), φ a = b → N.sign b = M.sign a ∧
        SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) φ a (M.direction a).someVector)
          (N.direction b).someVector) ∧
      ∀ g g', .mk g = M.mapClass → .mk g' = N.mapClass →
        ∃ g₁, g.1.HomotopicRel g₁ (Subtype.val ⁻¹' M.basepoints) ∧
          ∀ m n, φ m.1 = n.1 → g₁ m = g'.1 n := by
  have him {A : Set M.M} {B : Set N.M} : φ '' A = B ↔ ∀ m, φ m ∈ B ↔ m ∈ A :=
    ⟨fun h m => h ▸ φ.injective.mem_set_image, fun h => by
      rw [show A = φ ⁻¹' B from ext fun m => (h m).symm]
      exact image_preimage_eq _ φ.surjective⟩
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨hf ▸ f.isPreserving, him.2 fun m => hf ▸ f.mem_basepoints m,
      him.2 fun m => hf ▸ f.mem_marks m, fun a b hb => ?_, fun g g' hg hg' => ?_⟩
    · obtain rfl : f.mark a = b := Subtype.ext ((congrFun hf a).trans hb)
      exact ⟨f.sign_eq a, hf ▸ f.direction_eq a⟩
    · have h := f.mapClass_comp
      rw [← hg, ← hg'] at h
      exact ⟨_, (Quotient.exact h).symm, fun m n hm => congrArg g'.1
        (Subtype.ext ((congrFun hf m).trans hm))⟩
  · rintro ⟨ho, hb, hm, hd, hg⟩
    refine ⟨⟨φ, φ.isLocalDiffeomorph, φ.injective, φ.surjective.range_eq, ho, him.1 hb, him.1 hm,
      fun a => (hd a _ rfl).2, fun a => (hd a _ rfl).1, ?_⟩, rfl⟩
    obtain ⟨g, hg₀⟩ := Quotient.exists_rep M.mapClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep N.mapClass
    obtain ⟨g₁, h, h'⟩ := hg g g' hg₀ hg'
    rw [← hg₀, ← hg']
    refine Quotient.sound (s := BasedMap.setoid _ _ _ _) (h.trans ?_).symm
    convert ContinuousMap.HomotopicRel.refl g₁
    exact ContinuousMap.ext fun m => (h' m _ rfl).symm

end MarkedSurface.IsoOnto

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

theorem colour_track_of_eq_refl {L : ColouredSurface S φ} {h : L.toMarkedSurface.IsoOnto _ univ}
    (hh : h = .refl L.toMarkedSurface rfl) {p : L.Point} {a : L.marks} (γ : L.Track p a) :
    L.colour (h.track γ) = L.colour γ := by
  subst hh
  exact congrArg L.colour (MarkedSurface.IsoOnto.track_refl rfl γ)

/-- **Isomorphism is an equivalence relation** of coloured surfaces. -/
theorem isomorphic_equivalence :
    Equivalence fun K L : ColouredSurface S φ => Nonempty (K.IsoOnto L univ) where
  refl K := ⟨.refl K rfl⟩
  symm {K L} := fun ⟨F⟩ => by
    choose p t using L.exists_track
    let g := F.toMarkedIso.symm
    have h : F.toFun '' univ = univ := by rw [image_univ, F.range_eq]
    refine ⟨.ofTracks g (fun a => (t a).some) fun a => ?_⟩
    refine (eqToIso ?_) ≪≫ (F.colourIso (g.track (t a).some) _ rfl).symm
    exact (colour_track_of_eq_refl (F.toMarkedIso.symm_trans_self h) (t a).some).symm.trans
      (congrArg L.colour (MarkedSurface.IsoOnto.track_trans g F.toMarkedIso h _))
  trans {K L M} := fun ⟨F⟩ ⟨F'⟩ => ⟨F.trans F' (by rw [image_univ, F'.range_eq])⟩

end ColouredSurface

end FurtherTheory.GraphHQFT

end
