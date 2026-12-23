/-
Lemmas only: the partners of a system that follows a frame have guards.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Frame
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Guards
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Joining
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Room

/-!
# Guards off a tether

Let the circles of one system on the surface of a stage follow a frame and have room off its
windows.  Then the systems that bound on the other side have guards beside it: one finite set guards
all of them that cross it and miss a moved neighbourhood of the tether.

## Main results

* `FurtherProofs.ContactClass.hasGuards_upper`: the second systems beside a first one.
* `FurtherProofs.ContactClass.hasGuards_lower`: the first systems beside a second one.
-/

open Set Function Topology Canon FloerAnalysis HeegaardFloer
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FloerTheory FloerAnalysis.MOV FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] {κ : Type*} {a : Set (Set S)} {C : Set S}

/-- The tether lies in every closed set that leaves room off the windows. -/
theorem LeavesRoom.tether_subset {Z : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ} {ζ : ℂ}
    (h : LeavesRoom Z Ψ a C) (hζ : ζ = 1 ∨ ζ = I) : tether Z Ψ ζ ⊆ C := by
  rintro _ (hx | ⟨j, t, y, ht, hy, rfl⟩)
  · exact h.subset hx
  · refine interior_subset (h.image_subset j ⟨_, ?_, rfl⟩)
    have hn : ‖ζ‖ = 1 := by rcases hζ with rfl | rfl <;> simp
    have h1 : t ^ 2 = 1 / 4 := by rw [← sq_abs, ht]; norm_num
    have h2 : y ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hn, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M} {Z : Set A.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph A.diagram.Surface ℂ} {ζ : ℂ}

/-- The basepoints are joined in the frame to the edge of a closed set that leaves room, off the
circles that follow the frame. -/
private theorem exists_joinedIn {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hF : IsFrame Z Ψ) (hw : range A.diagram.w ⊆ Z) {C U : Set A.diagram.Surface}
    (h : Follows Z Ψ ζ (⋃₀ range fun i => range (c i)))
    (hC : LeavesRoom Z Ψ (range fun i => range (c i)) C) (hU : tether Z Ψ ζ ⊆ U) :
    ∃ q ∈ closure Cᶜ, ∀ m, JoinedIn (U ∩ (C \ Manifold3.circleSet c)) (A.diagram.w m) q := by
  obtain ⟨q, hq, hqC⟩ := hC.nonempty
  refine ⟨q, hqC, fun m => (hF.isPathConnected.joinedIn _ (hw ⟨m, rfl⟩) q hq).mono fun z hz =>
    ⟨hU (Or.inl hz), hC.subset hz, fun h' => disjoint_left.1 h.disjoint hz ?_⟩⟩
  rwa [sUnion_range]

/-- **Guards of the second systems** beside a first one that follows a frame. -/
theorem hasGuards_upper (hside : IsSide A.side) (f : Flavour)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {a : Fin A.diagram.d → Circle → A.diagram.Surface} (ha : IsSystem (range A.diagram.w) a)
    (haB : A.BoundsIn (closure A.side) a) (hF : IsFrame Z Ψ) (hw : range A.diagram.w ⊆ Z)
    (hζ : ζ = 1 ∨ ζ = I) (h : FollowsFreely Z Ψ ζ (range fun i => range (a i))) :
    HasGuards (range A.diagram.w) (tether Z Ψ ζ) a
      (fun c => IsSystem (range A.diagram.w) c ∧ A.BoundsIn A.sideᶜ c) (IsGuard o f s A a) where
  isSystem h := h.1
  step h hs := ⟨hs.2.1, h.2.of_isSystemStep (fun x => (A.map_mem x).2) hs⟩
  disjoint h := h.1
  move hQ h hi := h.move hQ hi
  exists_guard {U} hU hKU {E} hE hEa := by
    obtain ⟨hfol, C, hC⟩ := h
    obtain ⟨Φ, Q, hQ, hQU, hg⟩ := exists_guard_upper hside f o s ha hC.isClosed
      (by have := hC.isPreconnected; rwa [sUnion_range] at this)
      (fun i => hC.notSubset _ (mem_range_self i)) hU (exists_joinedIn hF hw hfol hC hKU) hE hEa
    exact ⟨Φ.restrict (union_subset_union_left E (hC.tether_subset hζ)), Q, hQ, hQU,
      fun c hc hx hd => hg c ⟨rfl, ha, hc.1, hx, haB, hc.2⟩ hd⟩

/-- **Guards of the first systems** beside a second one that follows a frame. -/
theorem hasGuards_lower [ConnectedSpace M.carrier] (hside : IsSide A.side) (f : Flavour)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {b : Fin A.diagram.d → Circle → A.diagram.Surface} (hb : IsSystem (range A.diagram.w) b)
    (hbB : A.BoundsIn A.sideᶜ b) (hF : IsFrame Z Ψ) (hw : range A.diagram.w ⊆ Z)
    (hζ : ζ = 1 ∨ ζ = I) (h : FollowsFreely Z Ψ ζ (range fun i => range (b i))) :
    HasGuards (range A.diagram.w) (tether Z Ψ ζ) b
      (fun c => IsSystem (range A.diagram.w) c ∧ A.BoundsIn (closure A.side) c)
      fun c => IsGuard o f s A c b where
  isSystem h := h.1
  step h hs := ⟨hs.2.1, h.2.of_isSystemStep (fun x => (A.map_mem x).1) hs⟩
  disjoint h := union_comm _ _ ▸ h.1
  move hQ h hi := h.moveLower hQ hb hi
  exists_guard {U} hU hKU {E} hE hEb := by
    obtain ⟨hfol, C, hC⟩ := h
    obtain ⟨Φ, Q, hQ, hQU, hg⟩ := exists_guard_lower hside f o s hb hC.isClosed
      (by have := hC.isPreconnected; rwa [sUnion_range] at this)
      (fun i => hC.notSubset _ (mem_range_self i)) hU (exists_joinedIn hF hw hfol hC hKU) hE hEb
    exact ⟨Φ.restrict (union_subset_union_left E (hC.tether_subset hζ)), Q, hQ, hQU,
      fun c hc hx hd => hg c ⟨rfl, hc.1, hb, crosses_symm hx, hc.2, hbB⟩ hd⟩

end FurtherProofs.ContactClass

end
