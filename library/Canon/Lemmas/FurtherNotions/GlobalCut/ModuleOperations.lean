import Canon.LanglandsStatement.GlobalNode

/-!
# The operations with the module as output

Among the operations of Hecke actions they are those whose marked position is the module; they are
a full subcategory, and a map to a part is just a factorisation through the part.  The inputs over
the module are the colours that act; the target may have other colours, and a colour that goes to
one of them does not act.

## Main results

* `FurtherNotions.GlobalCut.exists_toOperationObj_eq_iff`;
* `FurtherNotions.GlobalCut.existsUnique_hom`;
* `FurtherNotions.GlobalCut.mem_actingInputs_iff`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement HeckeActionOperad ModuleOperation

namespace FurtherNotions.GlobalCut

/-- **The operations with the module as output**: an operation is one of them exactly when its
marked position is that of the module. -/
theorem exists_toOperationObj_eq_iff (o : Operation HeckeActionOperad.toFinPtd.{w}) :
    (∃ ρ : ModuleOperation.{w}, ρ.toOperationObj = o) ↔ o.root = modulePosition o.tgt := by
  constructor
  · rintro ⟨ρ, rfl⟩
    rfl
  · intro h
    obtain ⟨X, Y, f, r⟩ := o
    exact ⟨⟨X, Y, f⟩, congrArg (Operation.mk X Y f) h.symm⟩

/-- The operations with the module as output are a full subcategory. -/
noncomputable def fullyFaithfulToOperation : ModuleOperation.toOperation.{w}.FullyFaithful where
  preimage f := f

variable {ρ ρ' : ModuleOperation.{w}}

/-- **A map to a part is a factorisation through the part**: the module goes to the module by
itself. -/
theorem existsUnique_hom (pre : ρ.src ⟶ ρ'.src) (post : ρ'.tgt ⟶ ρ.tgt)
    (fac : pre ≫ ρ'.hom ≫ post = ρ.hom) :
    ∃! f : ρ ⟶ ρ', Operation.Hom.pre f = pre ∧ Operation.Hom.post f = post :=
  ⟨⟨pre, post, fac, positionsMap_modulePosition post⟩, ⟨rfl, rfl⟩,
    fun _ h => Operation.Hom.ext h.1 h.2⟩

/-- **The colours that act are the Hecke inputs of the module**: their position goes to it. -/
theorem mem_actingInputs_iff (a : Fin ρ.src.points.index.card) :
    a ∈ actingInputs ρ ↔
      positionsMap ρ.hom (Fin.castAdd _ a) = some (modulePosition ρ.tgt) ∧
        (ρ.src.points.colour a).isHecke = true := by
  refine and_congr_left fun _ => ?_
  rw [positionsMap, Fin.addCases_left]
  by_cases h : (ρ.hom.act a).isSome
  · simp [h, modulePosition]
  · rw [if_neg h]
    refine iff_of_false h fun e => ?_
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 e
    have hv := congrArg Fin.val hb
    simp only [Fin.val_castAdd, modulePosition, Fin.val_natAdd] at hv
    omega

/-- A colour that goes to another colour of the target does not act on the module. -/
theorem notMem_actingInputs {a : Fin ρ.src.points.index.card} {b : Fin ρ.tgt.points.index.card}
    (h : ρ.hom.points.index a = some b) : a ∉ actingInputs ρ :=
  fun ha => not_isSome_act ρ.hom h ha.1

end FurtherNotions.GlobalCut
