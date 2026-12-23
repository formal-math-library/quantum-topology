/-
Cylinders with the same simplices have the same state sums, and a product cylinder has those of
the prism.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.RelativeStateSum
import Canon.Lemmas.Triangulation.Prism

/-!
# Cylinders with the simplices of the prism

The state sum of a cylinder sees its simplices, its two ends and the signs alone, not the
homeomorphism onto the product. A cylinder with no vertices but those of its ends, the bottom ones
first, and with the staircases as simplices has the simplices and the ends of the prism, so its
state space is the state space of the prism with some orientation.

## Main results

* `LatticeConjectures.exists_orientation_cylinderOperator_eq`
* `LatticeConjectures.exists_orientation_prism_cylinderOperator_eq`
* `LatticeConjectures.prism_ends_and_staircases`: the prism is such a cylinder.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
  {ι : I → I → I → I → Type*}
  (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))

/-- Two cylinders with the same vertices, simplices and ends have the same state sums, each
orientation of one giving one of the other. -/
theorem exists_orientation_cylinderOperator_eq (Z Z' : T.Cylinder)
    (hn : Z.toTriangulationB.numVertices = Z'.toTriangulationB.numVertices)
    (hf : ∀ s, s ∈ Z.toTriangulationB.faces ↔
      s.map (Fin.castOrderIso hn).toOrderEmbedding.toEmbedding ∈ Z'.toTriangulationB.faces)
    (hb : ∀ a, Fin.cast hn (Z.bottom a) = Z'.bottom a)
    (ht : ∀ a, Fin.cast hn (Z.top a) = Z'.top a) {o : T.Orientation 3} (ε : Z.Orientation o) :
    ∃ ε' : Z'.Orientation o,
      CraneYetter.cylinderOperator k θ S B Z' ε' = CraneYetter.cylinderOperator k θ S B Z ε := by
  obtain ⟨⟨N, F, _, _, _, _⟩, bot, top, _, _, _, _⟩ := Z
  obtain ⟨⟨N', F', _, _, _, _⟩, bot', top', _, _, _, _⟩ := Z'
  dsimp only at hn hf hb ht ⊢
  subst hn
  obtain rfl : F = F' := Set.ext fun s => by
    have h := hf s
    rwa [show (Fin.castOrderIso (rfl : N = N)).toOrderEmbedding.toEmbedding =
      Function.Embedding.refl _ from rfl, Finset.map_refl] at h
  obtain rfl : bot = bot' := RelEmbedding.ext fun a => by simpa using hb a
  obtain rfl : top = top' := RelEmbedding.ext fun a => by simpa using ht a
  exact ⟨⟨ε.sign, ε.boundary_eq⟩,
    by rw [cylinderOperator_eq_relStateSum, cylinderOperator_eq_relStateSum]; rfl⟩

/-- A cylinder with no vertices but those of its ends, the bottom ones first, and with the
staircases as simplices has the state sums of the prism. -/
theorem exists_orientation_prism_cylinderOperator_eq (Z : T.Cylinder)
    (hends : ∀ x, (∃ a, Z.bottom a = x) ∨ ∃ a, Z.top a = x)
    (hlt : ∀ a b, Z.bottom a < Z.top b)
    (hfaces : ∀ s t : Finset (Fin T.numVertices),
      s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding ∈ Z.toTriangulationB.faces ↔
        s ∪ t ∈ T.faces ∧ ∀ a ∈ s, ∀ b ∈ t, a ≤ b)
    {o : T.Orientation 3} (ε : Z.Orientation o) :
    ∃ ε' : T.prism.Orientation o, CraneYetter.cylinderOperator k θ S B T.prism ε' =
      CraneYetter.cylinderOperator k θ S B Z ε := by
  let f : Fin (T.numVertices + T.numVertices) → Fin Z.toTriangulationB.numVertices :=
    Fin.addCases Z.bottom Z.top
  have hfb : ∀ a, f (Fin.castAdd _ a) = Z.bottom a := fun a => Fin.addCases_left a
  have hft : ∀ a, f (Fin.natAdd _ a) = Z.top a := fun a => Fin.addCases_right a
  have hmono : StrictMono f := by
    intro x y h
    induction x using Fin.addCases with
    | left a =>
      induction y using Fin.addCases with
      | left b => rw [hfb, hfb]; exact Z.bottom.strictMono (Fin.lt_def.2 (Fin.lt_def.1 h))
      | right b => rw [hfb, hft]; exact hlt a b
    | right a =>
      induction y using Fin.addCases with
      | left b =>
        simp [Fin.lt_def] at h
        omega
      | right b =>
        rw [hft, hft]
        exact Z.top.strictMono (Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 h)))
  let e := hmono.orderIsoOfSurjective f fun x => (hends x).elim
    (fun ⟨a, ha⟩ => ⟨_, (hfb a).trans ha⟩) fun ⟨a, ha⟩ => ⟨_, (hft a).trans ha⟩
  have hn : Z.toTriangulationB.numVertices = T.prism.toTriangulationB.numVertices :=
    Fin.equiv_iff_eq.1 ⟨e.symm.toEquiv⟩
  have hcast : ∀ x, Fin.cast hn (f x) = x := fun x => by
    have : (e.trans (Fin.castOrderIso hn)) x = x := by
      rw [Subsingleton.elim (e.trans (Fin.castOrderIso hn)) (OrderIso.refl _)]
      rfl
    exact this
  refine exists_orientation_cylinderOperator_eq k θ S B Z T.prism hn (fun r => ?_)
    (fun a => by rw [← hfb]; exact hcast _) (fun a => by rw [← hft]; exact hcast _) ε
  classical
  set s := Finset.univ.filter fun a => Z.bottom a ∈ r
  set t := Finset.univ.filter fun a => Z.top a ∈ r
  have hr : r = s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding := by
    ext x
    rcases hends x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have : ∀ b, Z.top b ≠ Z.bottom a := fun b => (hlt a b).ne'
      simp [s, t, this]
    · have : ∀ b, Z.bottom b ≠ Z.top a := fun b => (hlt b a).ne
      simp [s, t, this]
  conv_lhs => rw [hr, hfaces]
  set r' : Finset (Fin (T.numVertices + T.numVertices)) :=
    r.map (Fin.castOrderIso hn).toOrderEmbedding.toEmbedding
  refine Iff.trans ?_ T.mem_prism_faces_iff.symm
  have hb : ∀ a, Fin.castAdd T.numVertices a ∈ r' ↔ a ∈ s := fun a => by
    rw [← hcast (Fin.castAdd _ a), hfb]
    refine (Finset.mem_map' _).trans ?_
    simp [s]
  have ht : ∀ a, Fin.natAdd T.numVertices a ∈ r' ↔ a ∈ t := fun a => by
    rw [← hcast (Fin.natAdd _ a), hft]
    refine (Finset.mem_map' _).trans ?_
    simp [t]
  have himg : r'.image (TriangulationB.prismProj T.numVertices) = s ∪ t := by
    ext a
    rw [Finset.mem_image, Finset.mem_union, ← hb, ← ht]
    refine ⟨?_, fun h => h.elim (fun h => ⟨_, h, TriangulationB.prismProj_castAdd _ a⟩)
      fun h => ⟨_, h, TriangulationB.prismProj_natAdd _ a⟩⟩
    rintro ⟨x, hx, rfl⟩
    induction x using Fin.addCases with
    | left b => exact Or.inl (by rwa [TriangulationB.prismProj_castAdd])
    | right b => exact Or.inr (by rwa [TriangulationB.prismProj_natAdd])
  refine Iff.trans ?_ (and_congr_left' (iff_of_eq (congrArg (· ∈ T.faces) himg)).symm)
  exact and_congr_right fun _ => ⟨fun h a b hta hsb => h b ((hb b).1 hsb) a ((ht a).1 hta),
    fun h a hsa b htb => h b a ((ht b).2 htb) ((hb a).2 hsa)⟩

/-- The prism has no vertices but those of its ends, the bottom ones first, and the staircases
as simplices. -/
theorem prism_ends_and_staircases (T : TriangulationB X) :
    (∀ x, (∃ a, T.prism.bottom a = x) ∨ ∃ a, T.prism.top a = x) ∧
      (∀ a b, T.prism.bottom a < T.prism.top b) ∧
      ∀ s t : Finset (Fin T.numVertices),
        s.map T.prism.bottom.toEmbedding ∪ t.map T.prism.top.toEmbedding ∈
            T.prism.toTriangulationB.faces ↔
          s ∪ t ∈ T.faces ∧ ∀ a ∈ s, ∀ b ∈ t, a ≤ b := by
  have hlt : ∀ a b : Fin T.numVertices, Fin.castAdd T.numVertices a < Fin.natAdd T.numVertices b :=
    fun a b => Fin.lt_def.2 (lt_of_lt_of_le a.isLt (Nat.le_add_right _ b))
  refine ⟨fun x => ?_, hlt, fun s t => T.mem_prism_faces_iff.trans ?_⟩
  · induction x using Fin.addCases with
    | left a => exact Or.inl ⟨a, rfl⟩
    | right a => exact Or.inr ⟨a, rfl⟩
  change _ ∧ (∀ a b, Fin.natAdd _ a ∈ s.map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∪
      t.map (Fin.natAddOrderEmb T.numVertices).toEmbedding →
    Fin.castAdd _ b ∈ s.map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∪
      t.map (Fin.natAddOrderEmb T.numVertices).toEmbedding → b ≤ a) ↔ _
  refine and_congr (iff_of_eq (congrArg (· ∈ T.faces) ?_)) ?_
  · change Finset.image (TriangulationB.prismProj T.numVertices)
      (s.map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∪
        t.map (Fin.natAddOrderEmb T.numVertices).toEmbedding :
          Finset (Fin (T.numVertices + T.numVertices))) = s ∪ t
    simp only [Finset.image_union, Finset.map_eq_image, Finset.image_image, Function.comp_def,
      RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply,
      TriangulationB.prismProj_castAdd, TriangulationB.prismProj_natAdd, Finset.image_id']
  · simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply]
    refine ⟨fun h a ha b hb => h b a (Or.inr ⟨b, hb, rfl⟩) (Or.inl ⟨a, ha, rfl⟩), ?_⟩
    rintro h a b (⟨x, -, e⟩ | ⟨x, hx, e⟩) (⟨y, hy, e'⟩ | ⟨y, -, e'⟩)
    · exact absurd e (hlt x a).ne
    · exact absurd e (hlt x a).ne
    · exact Fin.castAdd_injective _ _ e' ▸ Fin.natAdd_injective _ _ e ▸ h y hy x hx
    · exact absurd e' (hlt b y).ne'

end LatticeConjectures
