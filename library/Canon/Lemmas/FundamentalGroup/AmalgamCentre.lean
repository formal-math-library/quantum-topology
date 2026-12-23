/-
Two open pieces without centre meeting in an injective overlap.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.GroupTheory.CentreSplitting

/-!
# The centre of the group of a space cut into two pieces

A space covered by two open path connected pieces whose groups have trivial centre, and which meet
in a path connected set whose group injects into both, has a group with trivial centre, into which
the groups of the pieces inject: it is the amalgam of the two.

## Main results

* `FundamentalGroup.center_eq_bot_and_injective_of_openEmbeddings`
-/

open Set Function Topology
open Monoid (PushoutI)

universe u

namespace FundamentalGroup

/-- The class of the image of a loop, with a prescribed base point. -/
private theorem mapOfEq_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    {y : Y} (h : f x = y) (p : Path x x) :
    mapOfEq f h (fromPath (Path.Homotopic.Quotient.mk p)) =
      fromPath (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [mapOfEq_apply, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]

/-- **Two pieces without centre.** The group of their union has none, and theirs inject. -/
theorem center_eq_bot_and_injective_of_openEmbeddings {X : Type u} [TopologicalSpace X]
    {W : Bool → Type u} [∀ b, TopologicalSpace (W b)] [∀ b, PathConnectedSpace (W b)]
    {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z]
    (i : ∀ b, C(W b, X)) (hi : ∀ b, IsOpenEmbedding (i b)) (j : ∀ b, C(Z, W b))
    (hcomm : ∀ b z, i b (j b z) = i true (j true z)) (hcov : range (i true) ∪ range (i false) = univ)
    (hinter : range (i true) ∩ range (i false) ⊆ range (i true ∘ j true))
    (hZ : IsEmbedding (i true ∘ j true)) (z : Z) (hj : ∀ b, Injective (map (j b) z))
    (hcentre : ∀ b, Subgroup.center (FundamentalGroup (W b) (j b z)) = ⊥) :
    Subgroup.center (FundamentalGroup X (i true (j true z))) = ⊥ ∧
      ∀ b, Injective (mapOfEq (i b) (hcomm b z)) := by
  set x₀ := i true (j true z)
  let φ : ∀ b, FundamentalGroup Z z →* FundamentalGroup (W b) (j b z) := fun b => map (j b) z
  let e : ∀ b, W b ≃ₜ ↥(range (i b)) := fun b => (hi b).isEmbedding.toHomeomorph
  have hx : ∀ b, x₀ ∈ range (i b) := fun b => ⟨j b z, hcomm b z⟩
  have hie : ∀ b (y : ↥(range (i b))), i b ((e b).symm y) = y := fun b y =>
    congrArg Subtype.val ((e b).apply_symm_apply y)
  have hbase : ∀ b, (e b).symm ⟨x₀, hx b⟩ = j b z := fun b =>
    (hi b).injective ((hie b _).trans (hcomm b z).symm)
  let g : ∀ b, FundamentalGroup ↥(range (i b)) ⟨x₀, hx b⟩ →* PushoutI φ := fun b =>
    (PushoutI.of b).comp (mapOfEq ((e b).symm : C(↥(range (i b)), W b)) (hbase b))
  let k : C(↥(range (i true) ∩ range (i false)), Z) :=
    ⟨fun y => hZ.toHomeomorph.symm ⟨y, hinter y.2⟩,
      hZ.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hik : ∀ y, i true (j true (k y)) = y := fun y =>
    congrArg Subtype.val (hZ.toHomeomorph.apply_symm_apply ⟨(y : X), hinter y.2⟩)
  have hk : k ⟨x₀, hx true, hx false⟩ = z := hZ.injective (hik _)
  have hagree : ∀ b (hb : range (i true) ∩ range (i false) ⊆ range (i b))
      (c : FundamentalGroup ↥(range (i true) ∩ range (i false)) ⟨x₀, hx true, hx false⟩),
      g b (map (ContinuousMap.inclusion hb) _ c) = PushoutI.base φ (mapOfEq k hk c) := by
    intro b hb c
    rw [← PushoutI.of_apply_eq_base φ b]
    refine congrArg (PushoutI.of b) ?_
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rw [mapOfEq_mk]
    show mapOfEq ((e b).symm : C(↥(range (i b)), W b)) (hbase b) (fromPath
      (Path.Homotopic.Quotient.mk (p.map (ContinuousMap.inclusion hb).continuous))) = _
    refine (mapOfEq_mk _ _ _).trans ?_
    refine congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q)) (Path.ext (funext fun t =>
      (hi b).injective ?_))
    exact (hie b _).trans ((hik _).symm.trans (hcomm b _).symm)
  obtain ⟨ρ, ⟨hρt, hρf⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union (hi true).isOpen_range
    (hi false).isOpen_range hcov (isPathConnected_range (i true).continuous)
    (isPathConnected_range (i false).continuous)
    (by
      rw [subset_antisymm hinter fun y ⟨w, hw⟩ => ⟨⟨_, hw⟩, _, (hcomm false w).trans hw⟩]
      exact isPathConnected_range (by fun_prop))
    (hx true) (hx false) (g true) (g false)
    fun c => (hagree true inter_subset_left c).trans (hagree false inter_subset_right c).symm
  have hρ : ∀ b (y : FundamentalGroup ↥(range (i b)) ⟨x₀, hx b⟩),
      ρ (map ⟨Subtype.val, continuous_subtype_val⟩ _ y) = g b y := fun b => by
    cases b
    exacts [DFunLike.congr_fun hρf, DFunLike.congr_fun hρt]
  let Λ : PushoutI φ →* FundamentalGroup X x₀ :=
    PushoutI.lift (fun b => mapOfEq (i b) (hcomm b z)) (mapOfEq ((i true).comp (j true)) rfl)
      fun b => MonoidHom.ext fun c => by
        obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
        show mapOfEq (i b) (hcomm b z)
          (fromPath (Path.Homotopic.Quotient.mk (p.map (j b).continuous))) = _
        rw [mapOfEq_mk, mapOfEq_mk]
        exact congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
          (Path.ext (funext fun t => hcomm b _))
  have hsplit : ∀ b (w : FundamentalGroup (W b) (j b z)), ρ (mapOfEq (i b) (hcomm b z) w) =
      PushoutI.of (φ := φ) b w := fun b w => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
    have h1 : e b (j b z) = (⟨x₀, hx b⟩ : ↥(range (i b))) := Subtype.ext (hcomm b z)
    have h2 := hρ b (mapOfEq (e b : C(W b, ↥(range (i b)))) h1
      (fromPath (Path.Homotopic.Quotient.mk p)))
    rw [mapOfEq_mk] at h2
    rw [mapOfEq_mk]
    refine Eq.trans ?_ (h2.trans (congrArg (PushoutI.of b) ?_))
    · exact congrArg (fun q => ρ (fromPath (Path.Homotopic.Quotient.mk q)))
        (Path.ext (funext fun t => rfl))
    · rw [mapOfEq_mk]
      exact congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => (e b).symm_apply_apply _))
  refine ⟨?_, fun b w w' h => PushoutI.of_injective hj b
    ((hsplit b w).symm.trans ((congrArg ρ h).trans (hsplit b w')))⟩
  have hsurj : Surjective ρ := by
    intro y
    induction y using PushoutI.induction_on with
    | of b w => exact ⟨_, hsplit b w⟩
    | base c => exact ⟨_, (hsplit true _).trans (PushoutI.of_apply_eq_base φ true c)⟩
    | mul a b ha hb =>
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro ha hb
      exact ⟨a * b, map_mul _ _ _⟩
  have hback : Λ.comp ρ = MonoidHom.id _ := by
    obtain ⟨u, -, huniq⟩ := existsUnique_monoidHom_of_isOpen_union (hi true).isOpen_range
      (hi false).isOpen_range hcov (isPathConnected_range (i true).continuous)
      (isPathConnected_range (i false).continuous)
      (by
        rw [subset_antisymm hinter fun y ⟨w, hw⟩ => ⟨⟨_, hw⟩, _, (hcomm false w).trans hw⟩]
        exact isPathConnected_range (by fun_prop))
      (hx true) (hx false) (map ⟨Subtype.val, continuous_subtype_val⟩ _)
      (map ⟨Subtype.val, continuous_subtype_val⟩ _) fun c => by
        obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
        rfl
    have key : ∀ b (y : FundamentalGroup ↥(range (i b)) ⟨x₀, hx b⟩),
        Λ (ρ (map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) =
          map ⟨Subtype.val, continuous_subtype_val⟩ _ y := fun b y => by
      rw [hρ]
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
      simp only [g, Λ, MonoidHom.comp_apply, PushoutI.lift_of, mapOfEq_mk]
      exact congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => hie b _))
    exact (huniq _ ⟨MonoidHom.ext fun y => key true y, MonoidHom.ext fun y => key false y⟩).trans
      (huniq _ ⟨rfl, rfl⟩).symm
  have hinj : Injective ρ := fun a b h => by
    simpa using (DFunLike.congr_fun hback a).symm.trans
      ((congrArg Λ h).trans (DFunLike.congr_fun hback b))
  refine (Subgroup.eq_bot_iff_forall _).2 fun c hc => hinj ?_
  rw [map_one]
  refine Subgroup.mem_bot.1 ((PushoutI.center_eq_bot_of_bool (φ := φ) hj hcentre).le
    (Subgroup.mem_center_iff.2 fun y => ?_))
  obtain ⟨y, rfl⟩ := hsurj y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hc]

end FundamentalGroup
