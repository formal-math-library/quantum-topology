/-
Copies of the ball of a bistellar move in triangulations.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MoveHomeomorph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveValue

/-!
# Copies of the ball of a bistellar move

A bistellar move of triangulations with signs replaces one side of a pattern by the other.  Up to a
homeomorphism that fixes the boundary, the two triangulations are copies of the ball of the pattern.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_copies_move`: the copies.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat DGGPR
open DefectTQFT DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.Away (Agree)
open Canon.Stellar (push)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : BordismB.ClosedOrientedManifold 2} {V : BordismB S S'}
  {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ} {ε : p.T.Simplex 3 → ℤˣ}
  {ε' : q.T.Simplex 3 → ℤˣ} {v : Fin 5 ↪ ℕ} {P : Finset (Fin 5)} {σ : Bool}

/-- **The two sides of a bistellar move are copies of the ball of its pattern.** -/
theorem exists_copies_move (hex : p.IsExchangeOf q A₀ Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hv : A₀ ∪ Q = Finset.univ.map v) (hP : P.map v = Q)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hposp : ∀ (s : p.T.Simplex 3) l, l ∈ P → p.name ∘ s.vertex = v ∘ l.succAbove →
      (ε s == -1) = cellSign σ false l)
    (hposq : ∀ (s : q.T.Simplex 3) l, l ∉ P → q.name ∘ s.vertex = v ∘ l.succAbove →
      (ε' s == -1) = cellSign σ true l)
    (B : PatternBall σ P) (D : B.ball.Picture C) :
    ∃ (e : V.carrier ≃ₜ V.carrier)
      (heB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) (m : ℕ)
      (R : B.ball.Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m),
      (∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) ∧
      (∀ i, R.system i = bif i then (TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB
        else TetraSystem.ofTriangulation p.T ε hε.2.1) ∧
      ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).IsOriented V.orientation := by
  classical
  have hM := PatternBall.fiveCoordinates D
  have hmem₀ : ∀ t, B.miss false t ∈ P := fun t => by
    rw [← Finset.mem_coe, ← B.range_false]
    exact ⟨t, rfl⟩
  have hmem₁ : ∀ t, B.miss true t ∉ P := fun t hmem =>
    (show B.miss true t ∈ (P : Set (Fin 5))ᶜ from B.range_true ▸ ⟨t, rfl⟩) hmem
  have hQ : ∀ i, i ∈ range (B.miss false) ↔ v i ∈ Q := fun i => by
    rw [B.range_false, ← hP, Finset.mem_map']
    exact Iff.rfl
  have hA : ∀ i, i ∈ range (B.miss true) ↔ v i ∈ A₀ := fun i => by
    rw [B.range_true, Set.mem_compl_iff, Finset.mem_coe]
    have hi : v i ∈ A₀ ∪ Q := hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ i)
    constructor
    · exact fun hn => (Finset.mem_union.1 hi).resolve_right fun hq =>
        hn ((Finset.mem_map' v).1 (hP.symm ▸ hq))
    · exact fun ha hin => Finset.disjoint_left.1 hex.exchange.disjoint ha
        (hP ▸ Finset.mem_map_of_mem v hin)
  have hsurj : ∀ (T : TriangulationB V.carrier) (δ : T.Simplex 3 → ℤˣ),
      Manifold.IsFundamentalCycle V.orientation (T.signedChain δ) → ∀ x,
        ∃ (s : T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), s.toSingular y = x := fun T δ hδ x => by
    obtain ⟨t, y, hy⟩ := (TetraSystem.ofTriangulation T δ hδ.2.1).cell_surjective x
    exact ⟨_, y, hy⟩
  obtain ⟨E, sp, sq, e, H, hE, hEB, hspn, hsqn, hcp, hcq, hfar, hfix⟩ :=
    hex.exists_move_homeomorph hM false true hadm hbd hv hQ hA hop hoq (hsurj _ _ hε)
      (hsurj _ _ hε')
  have hfix' : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x := fun x hx => (hfix x hx).1
  have heB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix').trans (image_id' _)
  have hor₁ : ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).IsOriented V.orientation :=
    (SurgeryHQFT.isOriented_ofTriangulation hε').map_of_homotopy e heB H fun t x hx =>
      ((hfix x hx).2 t).symm ▸ hx
  -- the simplices away from the move
  let num := (Fintype.equivFin {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}).symm
  let fp := fun x => (num x).1
  have hright := fun x => hex.exists_simplex_right (fp x) (num x).2
  choose fq hfqn hfqQ using hright
  have hstarmem : ∀ {u : NamedTriangulation V.carrier ℕ} {s : u.T.Simplex 3} {l : Fin 5}
      {R : Finset ℕ}, u.name ∘ s.vertex = v ∘ l.succAbove → R ⊆ Finset.univ.map v → v l ∉ R →
      R ⊆ s.1.image u.name := fun {u s l R} hs hR hl a ha => by
    rw [← u.image_name_vertex, hs]
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hR ha)
    rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨j, rfl⟩
    · exact absurd ha hl
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hAsp : ∀ t, A₀ ⊆ (sp t).1.image p.name := fun t =>
    hstarmem (hspn t) (hv ▸ Finset.subset_union_left) fun ha =>
      Finset.disjoint_left.1 hex.exchange.disjoint ha ((hQ _).1 ⟨t, rfl⟩)
  have hQsq : ∀ t, Q ⊆ (sq t).1.image q.name := fun t =>
    hstarmem (hsqn t) (hv ▸ Finset.subset_union_right) fun hq =>
      Finset.disjoint_left.1 hex.exchange.disjoint ((hA _).1 ⟨t, rfl⟩) hq
  have hexq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint p.isFiniteComplex_faces h2 h1).1
        (hex.faces_eq ▸ hm))⟩
  have hinj : ∀ {u : NamedTriangulation V.carrier ℕ} {c : ℕ} (f : Fin c ↪ Fin 5)
      (g : Fin c → u.T.Simplex 3), (∀ t, u.name ∘ (g t).vertex = v ∘ (f t).succAbove) →
      Function.Injective g := fun {u c} f g hg t t' ht => by
    refine f.injective (Fin.succAbove_left_injective (funext fun j => v.injective ?_))
    have := congrFun (hg t) j
    rw [ht] at this
    exact this.symm.trans (congrFun (hg t') j)
  have hfqi : Function.Injective fq := fun x x' hx => by
    refine num.injective (Subtype.ext (p.eq_of_name_comp_eq ?_))
    show p.name ∘ (fp x).vertex = p.name ∘ (fp x').vertex
    rw [← hfqn x, ← hfqn x', hx]
  have hbp : Bijective (Sum.elim sp fp) :=
    bijective_star_far (hinj _ sp hspn) (Subtype.val_injective.comp num.injective) hAsp
      (fun x => (num x).2) (fun s hs => p.exists_eq_star hadm hv hQ hspn hs)
      fun s hs => ⟨num.symm ⟨s, hs⟩, congrArg Subtype.val (num.apply_symm_apply _)⟩
  have hbq : Bijective (Sum.elim sq fq) := by
    refine bijective_star_far (hinj _ sq hsqn) hfqi hQsq hfqQ
      (fun s hs => q.exists_eq_star hexq (by rw [Finset.union_comm, hv]) hA hsqn hs) fun s hs => ?_
    obtain ⟨s₀, hs₀, hA₀⟩ := hex.exists_simplex_left s hs
    refine ⟨num.symm ⟨s₀, hA₀⟩, q.eq_of_name_comp_eq ((hfqn _).trans ?_)⟩
    simp only [fp, Equiv.apply_symm_apply, hs₀]
  have hsign : ∀ x, ε' (fq x) = ε (fp x) := fun x => by
    have h₁ := hag (p.name ∘ (fp x).vertex ∘ (1 : Equiv.Perm (Fin 4)))
      (by simpa only [Equiv.Perm.coe_one, comp_id, p.image_name_vertex] using (num x).2)
      (by simpa only [Equiv.Perm.coe_one, comp_id, ← hfqn, q.image_name_vertex] using hfqQ x)
    rw [push_signedTuples_vertex_comp] at h₁
    rw [show p.name ∘ (fp x).vertex ∘ (1 : Equiv.Perm (Fin 4)) =
      q.name ∘ (fq x).vertex ∘ (1 : Equiv.Perm (Fin 4)) by simp [← hfqn],
      push_signedTuples_vertex_comp] at h₁
    exact Units.ext (by simpa using h₁)
  let sys : Bool → TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) := fun i => match i with
    | false => TetraSystem.ofTriangulation p.T ε hε.2.1
    | true => (TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB
  let inner : ∀ i, Fin (B.ball.system i).card ↪ Fin (sys i).card := fun i => match i with
    | false => ⟨fun t => Fintype.equivFin (p.T.Simplex 3) (sp t),
        (Equiv.injective _).comp fun t t' ht =>
          Sum.inl.inj (hbp.1 (ht : Sum.elim sp fp (Sum.inl t) = Sum.elim sp fp (Sum.inl t')))⟩
    | true => ⟨fun t => Fintype.equivFin (q.T.Simplex 3) (sq t),
        (Equiv.injective _).comp fun t t' ht =>
          Sum.inl.inj (hbq.1 (ht : Sum.elim sq fq (Sum.inl t) = Sum.elim sq fq (Sum.inl t')))⟩
  let outside : ∀ i, Fin (Fintype.card {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}) ↪
      Fin (sys i).card := fun i => match i with
    | false => ⟨fun x => Fintype.equivFin (p.T.Simplex 3) (fp x),
        (Equiv.injective _).comp fun x x' hx =>
          Sum.inr.inj (hbp.1 (hx : Sum.elim sp fp (Sum.inr x) = Sum.elim sp fp (Sum.inr x')))⟩
    | true => ⟨fun x => Fintype.equivFin (q.T.Simplex 3) (fq x),
        (Equiv.injective _).comp fun x x' hx =>
          Sum.inr.inj (hbq.1 (hx : Sum.elim sq fq (Sum.inr x) = Sum.elim sq fq (Sum.inr x')))⟩
  have hposout : ∀ x, (sys true).positive (outside true x) = (sys false).positive
      (outside false x) := fun x => by
    show (ε' ((Fintype.equivFin (q.T.Simplex 3)).symm (Fintype.equivFin _ (fq x))) == -1) =
      (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp x))) == -1)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsign]
  have hcellout : ∀ x, (sys true).cell (outside true x) = (sys false).cell (outside false x) :=
    fun x => by
      ext y
      show e (TriangulationB.Simplex.toSingular (T := q.T)
        ((Fintype.equivFin (q.T.Simplex 3)).symm (Fintype.equivFin _ (fq x))) y) =
          ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp x))).toSingular y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hfar _ (hfqQ x),
        q.toSingular_eq_of_names hex.coincide.symm (hfqn x)]
  have hcellout' : ∀ i i' o, (sys i).cell (outside i o) = (sys i').cell (outside i' o) := by
    rintro (_ | _) (_ | _) x <;> first | rfl | exact hcellout x | exact (hcellout x).symm
  obtain ⟨E', -, hE'c, -, hE'⟩ := p.exists_star_embedding hM false hspn hadm hv hQ
    hex.exchange.disjoint (hsurj _ _ hε)
  have hEE' : ∀ x, E x = E' x := fun x => by
    obtain ⟨t, y, rfl⟩ := (B.ball.system false).cell_surjective x
    exact (hcp t y).symm.trans (hE'c t y).symm
  refine ⟨e, heB, _, {
    system := sys
    embed := E
    embed_injective := fun _ _ _ h => hE h
    embed_notMem := hEB
    inner := inner
    outside := outside
    range_outside := ?_
    cell_inner := ?_
    cell_outside := hcellout'
    cell_ne := fun x hx i o y h => (hE' x fun hx' => hx'.2 hx).1 ((p.mem_farPart).2
      ⟨fp o, (num o).2, y, ?_⟩)
    positive_inner := ?_
    positive_outside := ?_ }, hfix', ?_, hor₁⟩
  · rintro (_ | _)
    exacts [range_equiv_comp_compl hbp (Fintype.equivFin _),
      range_equiv_comp_compl hbq (Fintype.equivFin (q.T.Simplex 3))]
  · rintro (_ | _) t y
    · show ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))).toSingular y = _
      rw [Equiv.symm_apply_apply]
      exact hcp t y
    · show e (TriangulationB.Simplex.toSingular (T := q.T)
        ((Fintype.equivFin (q.T.Simplex 3)).symm (Fintype.equivFin _ (sq t))) y) = _
      rw [Equiv.symm_apply_apply]
      exact hcq t y
  · rw [← hEE', ← h, hcellout' i false]
    show _ = ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp o))).toSingular y
    rw [Equiv.symm_apply_apply]
  · rintro (_ | _) t <;> refine Eq.trans ?_ (B.positive _ t).symm
    · show (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))) == -1) = _
      rw [Equiv.symm_apply_apply]
      exact hposp _ _ (hmem₀ t) (hspn t)
    · show (ε' ((Fintype.equivFin (q.T.Simplex 3)).symm (Fintype.equivFin _ (sq t))) == -1) = _
      rw [Equiv.symm_apply_apply]
      exact hposq _ _ (hmem₁ t) (hsqn t)
  · rintro (_ | _) (_ | _) x <;> first | rfl | exact hposout x | exact (hposout x).symm
  · rintro (_ | _) <;> rfl

end FurtherTheorems.GeneralisedOrbifolds

end
