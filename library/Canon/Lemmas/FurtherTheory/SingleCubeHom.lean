/-
The morphism of one-cube families given by a rectilinear embedding.
-/
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.FramedEmbedding

/-!
# A rectilinear embedding as a morphism of families of one cube

* `FurtherTheory.singleCubeHom ρ`: the morphism from one cube to one cube given by `ρ`.
-/

open CategoryTheory InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The family of one member, a single cube. -/
abbrev oneCube (n : ℕ) : CubeObj.Families n :=
  ⟨1, fun _ => ULift.up 1⟩

/-- The morphism of one cube to one cube given by a rectilinear embedding. -/
def singleCubeHom (ρ : RectMap n) : oneCube n ⟶ oneCube n :=
  ⟨fun i => Sum.inr ⟨i, ⟨Emb1.ofRect ρ, Emb1.isRect_ofRect ρ⟩⟩,
    fun _ _ g _ => g.1.injective_map,
    fun i i' _ _ _ hne _ _ => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

theorem singleCubeHom_apply (ρ : RectMap n) (i : Fin 1) :
    (singleCubeHom ρ).1 i = Sum.inr ⟨i, ⟨Emb1.ofRect ρ, Emb1.isRect_ofRect ρ⟩⟩ :=
  rfl

/-- Halving the first coordinate towards its positive end. -/
def upperHalf (m : ℕ) : RectMap (m + 1) :=
  ⟨(Fin.cons (1 / 2) 1, Fin.cons (1 / 2) 0), fun i => by
    induction i using Fin.cases with
    | zero => simp [abs_of_pos]; norm_num
    | succ j => simp⟩

end FurtherTheory
