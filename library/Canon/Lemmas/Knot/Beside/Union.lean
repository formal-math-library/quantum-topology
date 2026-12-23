/-
Cobordisms that are unions with a cylinder, and renumbered frames.
-/
import Canon.Lemmas.Knot.Cobordism.Relabel
import Canon.Lemmas.Knot.Beside.Step

/-!
# Unions with a cylinder, and renumberings

A cobordism with the points and the orientations of a cobordism and a cylinder is isotopic to
their union.  Frames that differ only in the numbering of the components are joined by a planar
isotopy in which nothing moves.

## Main definitions and results

* `Knot.CodeUnion.swap`: the union with the parts exchanged.
* `Knot.LinkCobordism.beside_isotopicB`: the union is unique up to isotopy.
* `Knot.Frame.exists_isPlanarIsotopy_of_link_eq`: frames that differ in the numbering.
* `Knot.swapEquiv`: the numbers of the components of a union with the parts exchanged.
-/

open scoped Manifold ContDiff Topology
open Set Diagram

noncomputable section

namespace Knot

variable {X Y P W W' : Σ P : PD, P.Orientation}

/-- The union with the parts exchanged. -/
def CodeUnion.swap (u : CodeUnion X P W) : CodeUnion P X W where
  crossing := (Equiv.sumComm _ _).trans u.crossing
  loop := (Equiv.sumComm _ _).trans u.loop
  edge_inl := u.edge_inr
  edge_inr := u.edge_inl
  isOver_inl := u.isOver_inr
  isOver_inr := u.isOver_inl
  out_inl := u.out_inr
  out_inr := u.out_inl

/-- A cobordism with the points and the positive pieces of a cobordism and of a cylinder is
isotopic to their union. -/
theorem LinkCobordism.beside_isotopicB {n₀ n₁ m : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
      {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
        {S : LinkCobordism L₀ L₁}
    (h : S.AvoidsLink K)
    {T : LinkCobordism (L₀.append K h.disjoint_left) (L₁.append K h.disjoint_right)}
    (hc : T.carrier = S.carrier ∪ (LinkCobordism.cylinder K).carrier)
    (hl : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart T.carrier T.coframe V φ)
    (hr : ∀ V φ, IsPositiveChart (LinkCobordism.cylinder K).carrier
      (LinkCobordism.cylinder K).coframe V φ → IsPositiveChart T.carrier T.coframe V φ) :
    (S.beside K h).IsotopicB T := by
  refine IsotopicB.of_forall_exists_chart (S := S.beside K h) hc.symm ?_
  rintro p (hp | hp)
  · obtain ⟨V, φ, hφ, hφ', hpV⟩ := exists_chart_beside_left h hp
    exact ⟨V, φ, hφ', hl V φ hφ, hpV⟩
  · obtain ⟨V, φ, hφ, hφ', hpV⟩ := exists_chart_beside_right h hp
    exact ⟨V, φ, hφ', hr V φ hφ, hpV⟩

/-- Two frames of one code that differ only in the numbering of the components are joined by a
planar isotopy in which nothing moves. -/
theorem Frame.exists_isPlanarIsotopy_of_link_eq (F G : Frame X) (e : Fin F.n ≃ Fin G.n)
    (hlink : ∀ i θ, G.link (e i) θ = F.link i θ)
    (hcomp : ∀ d, G.comp d = e (F.comp d)) (hpar : ∀ d, G.par d = F.par d)
    (hloop : ∀ j, (G.loop j : Fin G.n) = e (F.loop j)) :
    ∃ I : LinkCobordism F.link G.link,
      (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ F.link.carrier) ∧ IsPlanarIsotopy F G I := by
  have hcar : F.link.carrier = G.link.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e i, s, hlink i s⟩
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e.symm i, s, by rw [← hlink, Equiv.apply_symm_apply]⟩
  have hvel : ∀ x, F.link.velocityAt x = G.link.velocityAt x := fun x => by
    by_cases h : x ∈ F.link.carrier
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      rw [F.link.velocityAt_apply, ← hlink i s, G.link.velocityAt_apply, funext (hlink i)]
    · have h' : x ∉ G.link.carrier := hcar ▸ h
      rw [Link.velocityAt, dif_neg fun ⟨i, s, e'⟩ => h (mem_iUnion.2 ⟨i, s, e'⟩),
        Link.velocityAt, dif_neg fun ⟨i, s, e'⟩ => h' (mem_iUnion.2 ⟨i, s, e'⟩)]
  refine ⟨LinkCobordism.cylinderTo F.link G.link hcar hvel, fun _ _ => Iff.rfl,
    fun _ => F.link, e, ⟨fun i => (F.link.contDiff i).comp contDiff_snd, rfl,
      fun i θ => (hlink i θ).symm, fun _ _ _ => Iff.rfl⟩,
    fun _ _ => ⟨F.diagram, F.isProjectionOf⟩, fun d d' => ?_, fun j j' => ?_,
    fun j d' => ⟨False.elim, fun h => ?_⟩, fun d j' => ⟨False.elim, fun h => ?_⟩⟩
  · rw [carriesDart_still_iff F G (fun _ _ i θ => (F.isProjectionOf.1 i θ).symm)
      (fun d => hcomp d) (fun d => hpar d)]
    exact eq_comm
  · constructor
    · rintro rfl
      exact hloop j
    · intro h
      exact (F.loop.injective (Subtype.ext (e.injective ((hloop j').symm.trans h)))).symm
  · exact F.comp_ne_loopComponent d' j (e.injective ((hcomp d').symm.trans h))
  · exact F.comp_ne_loopComponent d j' (e.injective ((hloop j').symm.trans h)).symm

/-- The numbers of the components of a union, with the parts exchanged. -/
def swapEquiv (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

@[simp] theorem swapEquiv_castAdd {m n : ℕ} (i : Fin m) :
    swapEquiv m n (Fin.castAdd n i) = Fin.natAdd n i := by
  simp [swapEquiv]

@[simp] theorem swapEquiv_natAdd {m n : ℕ} (j : Fin n) :
    swapEquiv m n (Fin.natAdd m j) = Fin.castAdd m j := by
  simp [swapEquiv]

end Knot

end
