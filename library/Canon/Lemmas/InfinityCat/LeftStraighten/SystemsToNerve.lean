/-
Left systems form a trivial fibration over the coherent nerve of left fibrations.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.FaceSystems
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemBoundary
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemFill

/-!
# Left systems over the nerve of left fibrations

Left systems on the faces of a family over `S ⊗ ∂Δ[n + 1]` that lie over the faces of a simplex
`z` of the nerve of left fibrations give transports along the proper chains that agree with `z`.
These fill to a left system over `z`, so left systems form a trivial fibration over the nerve:
the second trivial fibration of straightening.

## Main results

* `InfinityCat.LeftStraighten.FaceSystems.agrees_toPartialSystem`.
* `InfinityCat.LeftStraighten.trivialFibrations_leftSystemsToNerve`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

/-- Systems on the faces with the functions of a simplex of the nerve along paths give transports
that agree with it. -/
theorem FaceSystems.agrees_toPartialSystem {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j]
    {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)} {e : Family B}
    {z : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2)))) (SSet.LFib S)}
    (σ : ∀ v : Fin (n + 2), System (e.pull (g v))
      fun a => (z.obj ⟨⟨(SimplexCategory.δ v).toOrderHom a⟩⟩).obj)
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v))
    (hσ : FaceSystems.Agree (X := fun i => (z.obj ⟨⟨i⟩⟩).obj) σ)
    (hpath : ∀ (v : Fin (n + 2)) (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ)
      (s : (Chains a b).obj d)
      (x : (z.obj ⟨(SimplexCategory.δ v).toOrderHom.uliftMap a⟩).obj.left.obj d),
      (σ v).along s x = pathValue z (Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s) x) :
    (FaceSystems.toPartialSystem (X := fun i => (z.obj ⟨⟨i⟩⟩).obj) σ hg hσ).Agrees := by
  intro a b d s x hs
  obtain ⟨v, hv⟩ : ∃ v, v ∉ out.mem ((out.ofPath a b).app d s) (Fin.last d.unop.len) := by
    by_contra h
    push Not at h
    exact hs (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a', rfl⟩ : ∃ a', (SimplexCategory.δ v).toOrderHom a' = a :=
    Fin.exists_succAbove_eq fun h => hv (h ▸ out.self_mem _ _)
  obtain ⟨b', rfl⟩ : ∃ b', (SimplexCategory.δ v).toOrderHom b' = b :=
    Fin.exists_succAbove_eq fun h => hv (h ▸ (out.mem_ofPath s _).2 (s.obj _).right)
  obtain ⟨J, hJ⟩ := out.exists_face_eq ((out.ofPath _ _).app d s) hv
  have hab : a' ≤ b' := (Fin.strictMono_succAbove v).le_iff_le.1
    ((s.obj (0 : Fin (d.unop.len + 1))).left_le _ (s.obj (0 : Fin (d.unop.len + 1))).right)
  have hmax : ∀ k, out.maxHom J k = b' := fun k => Fin.succAbove_right_injective
    ((out.maxHom_image (SimplexCategory.δ v).toOrderHom a' J k).symm.trans
      ((congrArg (fun K => out.maxHom K k) hJ).trans (out.maxHom_ofPath s k)))
  let s' := (out.toPath a' b' hab).app d J
  have hJ' : (out.ofPath (ULift.up a') (ULift.up b')).app d s' = J :=
    (out.ofPath_toPath hab J).trans (out.below_of_forall_eq hab J hmax)
  have hpush : Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s' = s :=
    out.ofPath_injective ((out.ofPath_push (SimplexCategory.δ v).toOrderHom s').trans
      ((congrArg ((out.image (SimplexCategory.δ v).toOrderHom a').app d) hJ').trans hJ))
  let p := FaceSystems.toPartialSystem (X := fun i => (z.obj ⟨⟨i⟩⟩).obj) σ hg hσ
  refine (p.app_congr _ (out.image_single (SimplexCategory.δ v).toOrderHom b').symm _
    (by rw [out.image_single]; exact out.single_mem_proper _ d)).trans ?_
  refine (FaceSystems.faceMap_image (X := fun i => (z.obj ⟨⟨i⟩⟩).obj) σ hg hσ v b' _
    (out.single b' d) _).trans ?_
  refine Eq.trans ?_ ((FaceSystems.faceMap_image (X := fun i => (z.obj ⟨⟨i⟩⟩).obj) σ hg hσ v a' x J
    (hJ.symm ▸ hs)).symm.trans
    (p.app_congr x hJ _ hs))
  refine congrArg ((e.pullMap (g v)).app d) ?_
  have hpv := (hpath v ⟨a'⟩ ⟨b'⟩ d s' x).trans
    (congrArg (fun t => pathValue z t x) hpush)
  exact (congrArg (fun w => ((σ v).map b').app d (w, out.single b' d)) hpv.symm).trans
    (((σ v).map_point b' _ _).trans (congrArg (fun I => ((σ v).map a').app d (x, I)) hJ'))

variable (S) in
/-- **Left systems form a trivial fibration over the ∞-category of left fibrations.** -/
theorem trivialFibrations_leftSystemsToNerve :
    SSet.trivialFibrations (leftSystemsToNerve S) := by
  refine trivialFibrations_leftSystemsToNerve_of fun n e he q hfam hcompat z hz => ?_
  let z' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2))))
    (SSet.LFib S) := z
  have hsys : ∀ v, ∃ σ : System (e.pull (S ◁ boundary.ι v))
      (fun a => (z'.obj ⟨⟨(SimplexCategory.δ v).toOrderHom a⟩⟩).obj),
      (q v).1 = ⟨_, _, σ⟩ ∧
      ∀ (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
        (x : (z'.obj ⟨(SimplexCategory.δ v).toOrderHom.uliftMap a⟩).obj.left.obj d),
        σ.along s x =
          pathValue z' (Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s) x := fun v => by
    rw [← hfam v]
    exact exists_system_of_toNerve_eq (SimplexCategory.δ v) z' (q v) (hz v)
  choose σ hσq hpath using hsys
  have hagree : FaceSystems.Agree (X := fun i => (z'.obj ⟨⟨i⟩⟩).obj) σ :=
    fun m v w θ θ' h => by
      rw [← hσq v, ← hσq w]
      exact hcompat m v w θ θ' h
  have := SSet.mono_whiskerLeft S (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  have hg : ∀ v, (S ◁ boundary.ι v) ≫ S ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι =
      S ◁ SSet.stdSimplex.map (SimplexCategory.δ v) := fun v => by
    rw [← MonoidalCategory.whiskerLeft_comp, boundary.ι_ι]
    rfl
  obtain ⟨E, h, hE, τ, hτ, hτz⟩ := PartialSystem.exists_fill he
    (FaceSystems.toPartialSystem (X := fun i => (z'.obj ⟨⟨i⟩⟩).obj) σ hg hagree)
    (FaceSystems.agrees_toPartialSystem σ hg hagree hpath)
  subst h
  refine ⟨⟨⟨E, fun i => (z'.obj ⟨⟨i⟩⟩).obj, τ⟩, hE, fun i => (z'.obj ⟨⟨i⟩⟩).property⟩,
    fun v => ?_, hτz⟩
  rw [hσq v]
  exact FaceSystems.restrict_eq (e₁ := E) (X := fun i => (z'.obj ⟨⟨i⟩⟩).obj)
    (g := fun v => S ◁ boundary.ι v) σ hg hagree τ hτ v

end InfinityCat.LeftStraighten
