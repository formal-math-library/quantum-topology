/-
Words over realised algebroids are Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.MapContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Nonzero
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Pointed
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.RealizedCoherence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordAlgebroids
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordFrames

/-!
# Words over realised algebroids

## Main definitions

* `pointedCat m`: the linear Gray category of words over the trivial algebroid and some others.

## Main results

* `invertibleContext_pointedCat`: it is a Morita context if these are realised.
-/

universe w u

open CategoryTheory HigherFusion Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

open Algebroid

variable {k : Type u} [Field k]

/-- Morita contexts do not depend on the names of their objects. -/
theorem InvertibleContext.of_reindex_id {n : ℕ}
    {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
    (h : InvertibleContext k (X.reindex fun i => i)) : InvertibleContext k X := h

/-- The free left modules at the elements of an algebroid give it back. -/
theorem Algebroid.eq_map_wordFrame {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}
    {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
    (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {o i : ι} {e : G o}
    (he : (A o).IsTrivial e) (h : ∀ g, ¬ IsZero (𝟙 ((A i).obj g g))) :
    A i = (ofFrames (wordGray hA hG hs) o (wordFrame hA hG hs he h)).map
      (cornerFunctor hA hG hs he) :=
  eq_map_ofFrames hA hG hs he _ (fun _ => rfl) (fun _ => rfl) (tensor_wordObject_eq he) fun _ => rfl

/-- The words over the trivial algebroid and a realised one are a Morita context. -/
theorem Algebroid.IsRealized.isInvertible {z : BimoduleContext k 0} {G : Type u}
    {A : Algebroid (gray z) G} (h : IsRealized z A) :
    ∀ (B : Fin 2 → Σ G : Type u, Algebroid (gray z) G), B 0 = ⟨PUnit, trivial (gray z)⟩ →
      B 1 = ⟨G, A⟩ → ∀ (hA : ∀ i, (B i).2.IsCoherent) (hG : ∀ i, Nonempty (B i).1)
        (hs : ∀ i, (B i).2.IsSplit),
        InvertibleContext k (wordCentralCat hA hG hs z.toCentralCat.central) := by
  induction h with
  | @ofFrames W y =>
    intro B h₀ h₁ hA hG hs
    obtain rfl : B = ![⟨PUnit, trivial _⟩, ⟨G, .ofFrames (gray W) 0 y⟩] :=
      funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    let y' : ∀ i : Fin 2, ((![⟨PUnit, trivial _⟩, ⟨G, .ofFrames (gray W) 0 y⟩] : Fin 2 →
        Σ G : Type u, Algebroid (gray ((corner 0).obj W)) G) i).1 → Frame (gray W) i 0
      | 0 => fun _ => Frame.trivial W 0
      | 1 => y
    exact invertibleContext_of_frames W (o := 0) (𝟙 _) (y := y')
      (Fin.forall_fin_two.2 ⟨trivial_eq_map W 0 _, rfl⟩) hA hG hs (e := PUnit.unit)
      ⟨fun _ => rfl, rfl, rfl, rfl⟩ rfl rfl
  | @map z z' θ A h ih =>
    intro B h₀ h₁ hA hG hs
    let C : Fin 2 → Σ G : Type u, Algebroid (gray z) G := ![⟨PUnit, trivial (gray z)⟩, ⟨G, A⟩]
    obtain rfl : B = fun i => ⟨(C i).1, (C i).2.map θ.1.functor⟩ := funext (Fin.forall_fin_two.2
      ⟨h₀.trans (congrArg (Sigma.mk PUnit.{u + 1}) (map_trivial θ.1.functor).symm), h₁⟩)
    have hz := isRealized_trivial z
    have hA' : ∀ i, (C i).2.IsCoherent := Fin.forall_fin_two.2 ⟨hz.isCoherent, h.isCoherent⟩
    have hs' : ∀ i, (C i).2.IsSplit := Fin.forall_fin_two.2 ⟨hz.exists_retract, h.exists_retract⟩
    have hn : ∀ i g, ¬ IsZero (𝟙 ((C i).2.obj g g)) :=
      Fin.forall_fin_two.2 ⟨hz.not_isZero, h.not_isZero⟩
    have he : (C 0).2.IsTrivial PUnit.unit := ⟨fun _ => rfl, rfl, rfl, rfl⟩
    let W : BimoduleContext k 1 := ⟨_, ih C rfl rfl hA' hG hs'⟩
    let θ' : (corner 0).obj W ⟶ z := ⟨cornerHom hA' hG hs' z.toCentralCat.central he,
      isWeakEquivalence_unitValueFunctor hA' hG hs' he⟩
    exact invertibleContext_of_frames W (o := 0) (θ' ≫ θ)
      (y := fun i => wordFrame hA' hG hs' he (hn i)) (fun i => congrArg (Algebroid.map θ.1.functor)
        (eq_map_wordFrame hA' hG hs' he (hn i))) hA hG hs (he.map _)
      (Subtype.ext (word_eq_id hA' he)) (Subtype.ext (word_eq_id hA' he))
  | @of_map z z' θ hθ A h ih =>
    intro B h₀ h₁ hA hG hs
    obtain rfl : B = ![⟨PUnit, trivial (gray z)⟩, ⟨G, A⟩] :=
      funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    let C : Fin 2 → Σ G : Type u, Algebroid (gray z) G := ![⟨PUnit, trivial (gray z)⟩, ⟨G, A⟩]
    have e : (⟨PUnit, (trivial (gray z)).map θ.1.functor⟩ : Σ G : Type u, Algebroid (gray z') G) =
        ⟨PUnit, trivial (gray z')⟩ := congrArg (Sigma.mk PUnit.{u + 1}) (map_trivial θ.1.functor)
    have hs' : ∀ i, ((C i).2.map θ.1.functor).IsSplit := Fin.forall_fin_two.2
      ⟨(map_trivial θ.1.functor).symm ▸ (isRealized_trivial z').exists_retract, h.exists_retract⟩
    exact InvertibleContext.of_reindex_id (invertibleContext_of_map hθ (fun i : Fin 2 => i)
      (e := PUnit.unit) ⟨fun _ => rfl, rfl, rfl, rfl⟩ (fun i j h => .inl h)
      (ih (fun i => ⟨(C i).1, (C i).2.map θ.1.functor⟩) e rfl (fun i => (hA i).map _) hG hs'))

/-- The linear Gray category of words over the trivial algebroid and some others. -/
abbrev pointedCat {n : ℕ} {z : BimoduleContext k 0} (m : Fin n → RealizedAlgebroid z) :
    CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 :=
  wordCentralCat (A := fun i => (pointed m i).toAlgebroid)
    (fun i => (pointed m i).isRealized.isCoherent) (fun i => (pointed m i).nonempty)
    (fun i => (pointed m i).isRealized.exists_retract) z.toCentralCat.central

/-- **Words over realised algebroids** are a Morita context. -/
theorem invertibleContext_pointedCat {n : ℕ} {z : BimoduleContext k 0}
    (m : Fin n → RealizedAlgebroid z) : InvertibleContext k (pointedCat m) := by
  have he := isTrivial_pointed m
  have key (i : Fin (n + 1)) (hi : i = 0) : ∃ e, (pointed m i).toAlgebroid.IsTrivial e := by
    subst hi
    exact ⟨_, he⟩
  refine invertibleContext_of_pairs _ (fun j => ?_) fun i j hij U => ?_
  · exact invertibleContext_of_map (θ := 𝟙 z) ⟨Function.surjective_id, fun _ _ =>
        Function.surjective_id⟩ ![0, j] he
      (Fin.forall_fin_two.2 ⟨fun _ _ => .inr (key _ rfl), Fin.forall_fin_two.2
        ⟨fun h => .inr (key _ h), fun _ => .inl rfl⟩⟩)
      ((pointed m j).isRealized.isInvertible (fun i => ⟨_,
        (pointed m (![0, j] i)).toAlgebroid.map (𝟙 z : z ⟶ z).1.functor⟩) rfl rfl
          (fun i => (pointed m (![0, j] i)).isRealized.isCoherent)
          (fun i => (pointed m (![0, j] i)).nonempty)
          (fun i => (pointed m (![0, j] i)).isRealized.exists_retract))
  · obtain ⟨U, hU⟩ := U
    cases hU with
    | one => exact (hij rfl).elim
    | word g r h =>
      refine ⟨⟨_, .word g r PUnit.unit⟩, ⟨_, .word PUnit.unit ((gray z).unit 0) h⟩, Subtype.ext ?_⟩
      have hA (i : Fin (n + 1)) := (pointed m i).isRealized.isCoherent
      refine (Algebroid.word_comp hA (j := 0) g r PUnit.unit PUnit.unit _ h).trans
        (congrArg (Algebroid.word hA g · h) ?_)
      rw [he.obj, (gray z).unit_tensor, (gray z).tensor_unit]

end FurtherProofs.MultifusionClassification
