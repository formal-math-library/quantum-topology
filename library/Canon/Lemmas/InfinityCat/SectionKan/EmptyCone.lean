import Canon.Lemmas.InfinityCat.CommutativeModules.SegalCone
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Cones on nothing in the opposite

A cone on an empty category in the opposite of `X` is a colimit cone over `p` as soon as its
vertex is final over `p`.

## Main results

* `InfinityCat.NerveCone.isColimitOver_opFunctor_map_of_isEmpty`
-/

universe u

open CategoryTheory Simplicial SSet Opposite

noncomputable section

namespace InfinityCat.NerveCone

open SegalCone

variable {K : Type u} [Category.{0} K] [IsEmpty K] {X S : SSet.{u}} {p : X ⟶ S}

/-- A cone on nothing with vertex final over the base is a colimit cone in the opposite. -/
theorem isColimitOver_opFunctor_map_of_isEmpty (F : nerve (Join K (Fin 1)) ⟶ X.op)
    (h : IsFinalOver p
      (opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1)))))) :
    IsColimitOver (opFunctor.map p) F := by
  have : IsDiscrete K := { subsingleton := fun a ↦ isEmptyElim a, eq_of_hom := fun {a} ↦ isEmptyElim a }
  intro r f w hfw hf
  have hfw' : ∀ d (x : (rim K (r + 1) : SSet.{u}).obj d),
      p.app d (opObjEquiv (f.app d x)) = opObjEquiv (w.app d x.1) := fun d x ↦
    congrArg opObjEquiv (congrArg (fun ψ ↦ ψ.app d x) hfw)
  obtain ⟨σ, hσ, hσp⟩ := h r (revDesc _ _ (freeChain K (r + 1)) (fun _ _ h ↦ freeChain_mem_rim h) f)
    (revRestrict w (freeChain K (r + 1))) (by ext d z; exact hfw' d ⟨_, freeChain_mem_rim z.2⟩)
    (by
      rw [← hf]
      refine congrArg (fun x ↦ opObjEquiv (f.app _ x)) (Subtype.ext (chain_ext fun i ↦ ?_))
      change Join.right (Fin.last (r + 1)).rev = Join.right 0
      rw [Fin.rev_last])
  have hall : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Join K (Fin (r + 2)))).obj d),
      ∃ z, (freeChain K (r + 1)).app d z = x := fun d x ↦
    (exists_chain (d := d.unop.len) x).resolve_right fun ⟨c, _⟩ ↦ isEmptyElim c
  have hA : (⊤ : (nerve (Join K (Fin (r + 2)))).Subcomplex) ≤
      Subcomplex.range (freeChain K (r + 1)) := fun d x _ ↦ hall d x
  have : Mono (freeChain K (r + 1)) :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 (freeChain_injective d)
  let G : nerve (Join K (Fin (r + 2))) ⟶ X.op :=
    Subcomplex.lift (𝟙 _) (fun d x _ ↦ hA d trivial) ≫
      inv (Subcomplex.toRange (freeChain K (r + 1))) ≫ revLift σ
  have hG : ∀ d z, G.app d ((freeChain K (r + 1)).app d z) =
      opObjEquiv.symm (σ.app d (revSimplex z)) := fun d z ↦
    congrArg ((revLift σ).app d) (congrArg (fun ψ ↦ ψ.app d z)
      (IsIso.hom_inv_id (Subcomplex.toRange (freeChain K (r + 1)))))
  refine ⟨G, ?_, ?_⟩
  · ext d ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := hall d x
    obtain ⟨l, hl⟩ := id hx
    refine (hG d z).trans (opObjEquiv.injective ?_)
    have hb : revSimplex z ∈ (∂Δ[r + 1] : (Δ[r + 1] : SSet.{u}).Subcomplex).obj d := by
      refine (mem_boundary_iff_notMem_range _).2 ⟨l.rev, ?_⟩
      rintro ⟨i, hi⟩
      exact hl i.rev ((freeChain_obj z i.rev).trans (congrArg Join.right
        (Fin.rev_injective ((asOrderHom_revSimplex z i).symm.trans hi))))
    refine (congrArg (fun ψ ↦ ψ.app d ⟨_, hb⟩) hσ).trans ?_
    exact congrArg (fun y ↦ opObjEquiv (f.app d y)) (Subtype.ext
      (congrArg ((freeChain K (r + 1)).app d) (revSimplex_revSimplex z)))
  · ext d x
    obtain ⟨z, rfl⟩ := hall d x
    refine (congrArg ((opFunctor.map p).app d) (hG d z)).trans (opObjEquiv.injective ?_)
    refine (congrArg (fun ψ ↦ ψ.app d (revSimplex z)) hσp).trans ?_
    exact congrArg (fun y ↦ opObjEquiv (w.app d ((freeChain K (r + 1)).app d y)))
      (revSimplex_revSimplex z)

end InfinityCat.NerveCone
