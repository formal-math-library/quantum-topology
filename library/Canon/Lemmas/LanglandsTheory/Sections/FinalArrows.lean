import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Relatively final arrows are final

Let `z` be a vertical arrow `F m ⟶ d` over a map `q` that is final over its target.  Then it is
strongly final among all arrows from values of `F` to `d`: a boundary of arrows to `d` factors
through `z` by finality, the factorisations compose to a homotopy of the boundary to the constant
one, and the constant one extends.  So right adjoints relative to a base on some of the objects
have final values among all objects (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `LanglandsTheory.Sections.exists_factorisation`: the boundary through `z`.
* `LanglandsTheory.Sections.exists_composite`: the composed arrows.
* `LanglandsTheory.Sections.exists_isStronglyFinal_of_isFinalOver`: the finality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace LanglandsTheory.Sections

variable {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}

/-- The last vertex of a boundary, as a constant map. -/
abbrev lastConst (n : ℕ) :
    (∂Δ[n + 1] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  SSet.const (boundaryVertex n (Fin.last (n + 1)))

/-- An end of the interval as a face has only the constant simplices. -/
theorem eq_endSimplex_of_mem_face {i : Fin 2} :
    ∀ {k : SimplexCategoryᵒᵖ} {r : (Δ[1] : SSet.{u}).obj k},
      r ∈ (stdSimplex.face {i} : (Δ[1] : SSet.{u}).Subcomplex).obj k → r = endSimplex k i := by
  rintro ⟨⟨l⟩⟩ r hr
  exact SSet.stdSimplex.ext _ _ fun j =>
    Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ r).1 hr j)

/-- The constant simplices lie in the end. -/
theorem endSimplex_mem_face (i : Fin 2) (k : SimplexCategoryᵒᵖ) :
    endSimplex.{u} k i ∈ (stdSimplex.face {i} : (Δ[1] : SSet.{u}).Subcomplex).obj k := by
  obtain ⟨⟨l⟩⟩ := k
  exact (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl

/-- The prescribed part of cylinders on boundaries: both ends and the last vertex. -/
abbrev endsAndLast (n : ℕ) : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  (stdSimplex.face {0} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd _ _) ⊔
    (((stdSimplex.face {Fin.last (n + 1)}).preimage
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).preimage (fst _ _) ⊔
      (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd _ _))

/-- The simplices of a boundary in its last vertex are the constant ones. -/
theorem mem_last_iff {n : ℕ} : ∀ {k : SimplexCategoryᵒᵖ} (a : (∂Δ[n + 1] : SSet.{u}).obj k),
    a ∈ ((stdSimplex.face {Fin.last (n + 1)}).preimage
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).obj k ↔
        a = (lastConst n).app k a := by
  rintro ⟨⟨l⟩⟩ a
  refine ⟨fun h => boundary_eq_const a fun i =>
    Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ a.1).1 h i), fun h => ?_⟩
  refine (stdSimplex.mem_face_iff _ a.1).2 fun i => Finset.mem_singleton.2 ?_
  exact congrArg (fun b : (∂Δ[n + 1] : SSet.{u}).obj _ => stdSimplex.asOrderHom b.1 i) h

/-- A cylinder of vertical arrows is read at each of them. -/
theorem arrow_app {T : SSet.{u}} (φ : T ⟶ vertArrows q F (𝟙 N)) {k : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj k) (x : T.obj k) :
    (vertArrows.arrow φ).app k (s, x) =
      (vertArrows.arrow (𝟙 (vertArrows q F (𝟙 N)))).app k (s, φ.app k x) := by
  conv_lhs => rw [← Category.comp_id φ, vertArrows.arrow_comp]
  rfl

/-- The smaller of an end and a point of the interval. -/
theorem intervalMin_endSimplex : ∀ {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k),
    intervalMin.app k (endSimplex k 0, t) = endSimplex k 0 ∧
    intervalMin.app k (t, endSimplex k 0) = endSimplex k 0 ∧
    intervalMin.app k (endSimplex k 1, t) = t ∧ intervalMin.app k (t, endSimplex k 1) = t := by
  rintro ⟨⟨l⟩⟩ t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine SSet.stdSimplex.ext _ _ fun i => ?_
  exacts [min_eq_left (Fin.zero_le (stdSimplex.asOrderHom t i)),
    min_eq_right (Fin.zero_le (stdSimplex.asOrderHom t i)),
    min_eq_right (Fin.le_last (stdSimplex.asOrderHom t i)),
    min_eq_left (Fin.le_last (stdSimplex.asOrderHom t i))]

variable (q F) in
/-- The identities of the values of a family of objects, as vertical arrows. -/
theorem exists_identityArrows {T : SSet.{u}} (g : T ⟶ M) :
    ∃ s₀ : T ⟶ vertArrows q F (𝟙 N), ∀ k (x : T.obj k),
      (vertArrows.π₀ q F (𝟙 N)).app k (s₀.app k x) = g.app k x ∧
      (vertArrows.π₁ q F (𝟙 N)).app k (s₀.app k x) = F.app k (g.app k x) ∧
      ∀ s, (vertArrows.arrow (𝟙 _)).app k (s, s₀.app k x) = F.app k (g.app k x) := by
  obtain ⟨s₀, h₀, h₁, ha⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
    g (g ≫ F) (snd _ _ ≫ g ≫ F) (by rw [lift_snd_assoc, Category.id_comp])
    (by rw [lift_snd_assoc, Category.id_comp, Category.comp_id]) (by simp only [Category.assoc])
  exact ⟨s₀, fun k x => ⟨congrArg (fun φ => φ.app k x) h₀, congrArg (fun φ => φ.app k x) h₁,
    fun s => (arrow_app s₀ s x).symm.trans (congrArg (fun φ => φ.app k (s, x)) ha)⟩⟩

/-- The square of an arrow that shrinks to the identity of its source. -/
theorem exists_minSquare (z : (vertArrows q F (𝟙 N)) _⦋0⦌) (ε : Δ[1] ⟶ N)
    (hεz : vertArrows.arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ ε)
    (hε0 : ∀ k, ε.app k (endSimplex k 0) = N.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
      (F.app _ ((vertArrows.π₀ q F (𝟙 N)).app _ z))) :
    ∃ sV : (Δ[1] : SSet.{u}) ⟶ vertArrows q F (𝟙 N), ∀ k (r : (Δ[1] : SSet.{u}).obj k),
      (vertArrows.π₀ q F (𝟙 N)).app k (sV.app k r) =
        M.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ((vertArrows.π₀ q F (𝟙 N)).app _ z) ∧
      (vertArrows.π₁ q F (𝟙 N)).app k (sV.app k r) = ε.app k r ∧
      ∀ s, (vertArrows.arrow (𝟙 _)).app k (s, sV.app k r) =
        ε.app k (intervalMin.app k (s, r)) := by
  have hεq : ε ≫ q = SSet.const (q.app _ (F.app _ ((vertArrows.π₀ q F (𝟙 N)).app _ z))) := by
    have h := congrArg (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·)
      (vertArrows.arrow_comp_proj (SSet.const (X := Δ[0]) z))
    simp only [hεz, Category.assoc, lift_fst_assoc, Category.id_comp, lift_snd_assoc] at h
    rw [h]
    simp only [← Category.assoc, const_comp, comp_const]
  obtain ⟨sV, h₀, h₁, ha⟩ := vertArrows.exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
    (SSet.const ((vertArrows.π₀ q F (𝟙 N)).app _ z) : (Δ[1] : SSet.{u}) ⟶ M) ε (intervalMin ≫ ε)
    (by
      rw [const_comp]
      ext k t
      exact (congrArg (ε.app k) (intervalMin_endSimplex t).1).trans (hε0 k))
    (by
      rw [Category.comp_id]
      ext k t
      exact congrArg (ε.app k) (intervalMin_endSimplex t).2.2.1)
    (by rw [Category.assoc, hεq, comp_const]; simp only [const_comp, comp_const]; rfl)
  exact ⟨sV, fun k r => ⟨congrArg (fun φ => φ.app k r) h₀, congrArg (fun φ => φ.app k r) h₁,
    fun s => (arrow_app sV s r).symm.trans (congrArg (fun φ => φ.app k (s, r)) ha)⟩⟩

variable (z : (vertArrows q F (𝟙 N)) _⦋0⦌)

/-- **A boundary of arrows factors through an arrow final over its target**: a homotopy of its
sources to the source of `z` with a square over it, prescribed at the ends and the last vertex. -/
theorem exists_factorisation (hz : IsFinalOver (vertArrows.π₁ q F (𝟙 N)) z) {n : ℕ}
    (g : (∂Δ[n + 1] : SSet.{u}) ⟶ M) (H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ N)
    (ε : Δ[1] ⟶ N) (hH₀ : ι₀ ≫ H = g ≫ F)
    (hH₁ : ι₁ ≫ H = SSet.const ((vertArrows.π₁ q F (𝟙 N)).app _ z))
    (hg : g.app _ (boundaryVertex n (Fin.last (n + 1))) = (vertArrows.π₀ q F (𝟙 N)).app _ z)
    (hε : lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 Δ[1]) ≫ H = ε)
    (hεz : vertArrows.arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ ε) :
    ∃ (G : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ M)
      (W : Δ[1] ⊗ ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⟶ N),
      endIncl 0 _ ≫ W = G ≫ F ∧ endIncl 1 _ ≫ W = H ∧
      (∀ k (a : (∂Δ[n + 1] : SSet.{u}).obj k), G.app k (a, endSimplex k 0) = g.app k a ∧
        G.app k (a, endSimplex k 1) =
          (SSet.const ((vertArrows.π₀ q F (𝟙 N)).app _ z) : _ ⟶ M).app k a ∧
        ∀ s, W.app k (s, (a, endSimplex k 0)) = H.app k (a, endSimplex k 0) ∧
          W.app k (s, (a, endSimplex k 1)) = ε.app k s) ∧
      ∀ k (a : (∂Δ[n + 1] : SSet.{u}).obj k), a = (lastConst n).app k a → ∀ r,
        G.app k (a, r) = (SSet.const ((vertArrows.π₀ q F (𝟙 N)).app _ z) : _ ⟶ M).app k a ∧
        ∀ s, W.app k (s, (a, r)) = ε.app k (intervalMin.app k (s, r)) := by
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let pm : (A : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let m := (vertArrows.π₀ q F (𝟙 N)).app _ z
  let d := (vertArrows.π₁ q F (𝟙 N)).app _ z
  let α := vertArrows.arrow (𝟙 (vertArrows q F (𝟙 N)))
  have har : ∀ {T : SSet.{u}} (φ : T ⟶ vertArrows q F (𝟙 N)) k s x,
      (vertArrows.arrow φ).app k (s, x) = α.app k (s, φ.app k x) := fun φ k s x =>
    arrow_app φ s x
  have hεH : ∀ k r, ε.app k r = H.app k ((A : SSet.{u}).map
      (SimplexCategory.const k.unop ⦋0⦌ 0).op pm, r) := fun k r =>
    (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ N => φ.app k r) hε).symm
  have hH₀' : ∀ k a, H.app k (a, endSimplex k 0) = F.app k (g.app k a) := fun k a =>
    congrArg (fun φ : (A : SSet.{u}) ⟶ N => φ.app k a) hH₀
  have hH₁' : ∀ k a, H.app k (a, endSimplex k 1) =
      N.map (SimplexCategory.const k.unop ⦋0⦌ 0).op d := fun k a =>
    congrArg (fun φ : (A : SSet.{u}) ⟶ N => φ.app k a) hH₁
  have hgpm : ∀ k, g.app k ((A : SSet.{u}).map (SimplexCategory.const k.unop ⦋0⦌ 0).op pm) =
      M.map (SimplexCategory.const k.unop ⦋0⦌ 0).op m := fun k =>
    (NatTrans.naturality_apply g _ pm).trans (congrArg _ hg)
  have hε0 : ∀ k, ε.app k (endSimplex k 0) =
      N.map (SimplexCategory.const k.unop ⦋0⦌ 0).op (F.app _ m) := fun k =>
    (hεH k _).trans ((hH₀' k _).trans ((congrArg (F.app k) (hgpm k)).trans
      (NatTrans.naturality_apply F _ m)))
  obtain ⟨s₀, hx₀⟩ := exists_identityArrows q F (fst (A : SSet.{u}) Δ[1] ≫ g)
  obtain ⟨sV, hxV⟩ := exists_minSquare z ε hεz hε0
  -- agreement at the vertices
  let c : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ Δ[1]) := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  have e₀ : lift (SSet.const pm) (c 0) ≫ s₀ = c 0 ≫ sV := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · ext k w
      exact (hx₀ k _).1.trans ((hgpm k).trans (hxV k _).1.symm)
    · ext k w
      exact (hx₀ k _).2.1.trans ((hH₀' k _).symm.trans ((hεH k _).symm.trans (hxV k _).2.1.symm))
    · ext k ⟨s, w⟩
      refine (har _ k s w).trans (Eq.trans ?_ (har _ k s w).symm)
      refine ((hx₀ k _).2.2 s).trans (Eq.trans ?_ ((hxV k (endSimplex k 0)).2.2 s).symm)
      exact ((hH₀' k _).symm.trans (hεH k _).symm).trans
        (congrArg (ε.app k) (intervalMin_endSimplex s).2.1).symm
  have e₁ : c 1 ≫ sV = SSet.const z := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · ext k w
      exact (hxV k _).1.trans (NatTrans.naturality_apply (vertArrows.π₀ q F (𝟙 N)) _ z).symm
    · ext k w
      exact (hxV k _).2.1.trans ((hεH k _).trans ((hH₁' k _).trans
        (NatTrans.naturality_apply (vertArrows.π₁ q F (𝟙 N)) _ z).symm))
    · ext k ⟨s, w⟩
      refine (har _ k s w).trans (Eq.trans ?_
        (congrArg (fun φ => φ.app k (s, w)) hεz).symm)
      exact ((hxV k (endSimplex k 1)).2.2 s).trans
        (congrArg (ε.app k) (intervalMin_endSimplex s).2.2.2)
  -- gluing
  let star : ∀ k : SimplexCategoryᵒᵖ, (Δ[0] : SSet.{u}).obj k := fun k =>
    (Δ[0] : SSet.{u}).map (SimplexCategory.const k.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)
  let QV : ((A : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    ((stdSimplex.face {Fin.last (n + 1)}).preimage A.ι).preimage (fst _ _)
  let Q₀ : ((A : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (stdSimplex.face {0} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let Q₁ : ((A : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd _ _)
  obtain ⟨f₁, hf₁V, hf₁₁⟩ := exists_glue QV Q₁ (QV ⊔ Q₁) le_rfl (QV.ι ≫ snd _ _ ≫ sV)
    (SSet.const z) (by
      rintro k ⟨a, r⟩ - h₁
      obtain rfl : r = endSimplex k 1 := eq_endSimplex_of_mem_face h₁
      exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ vertArrows q F (𝟙 N) => φ.app k (star k)) e₁)
  obtain ⟨f, hf₀, hf'⟩ := exists_glue Q₀ (QV ⊔ Q₁) (endsAndLast n) le_rfl (Q₀.ι ≫ s₀) f₁ (by
    rintro k ⟨a, r⟩ h₀ hB
    obtain rfl : r = endSimplex k 0 := eq_endSimplex_of_mem_face h₀
    rcases id hB with h | h
    · refine Eq.trans ?_ (hf₁V k _ hB h).symm
      change s₀.app k (a, endSimplex k 0) = sV.app k (endSimplex k 0)
      rw [(mem_last_iff a).1 h]
      exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ vertArrows q F (𝟙 N) => φ.app k (star k)) e₀
    · exfalso
      obtain ⟨⟨l⟩⟩ := k
      have := congrArg (fun r => stdSimplex.asOrderHom r 0) (eq_endSimplex_of_mem_face h)
      exact absurd (this : (0 : Fin 2) = 1) Fin.zero_ne_one)
  have hVε : ∀ k a r, a = (lastConst n).app k a → H.app k (a, r) = ε.app k r := fun k a r ha =>
    (congrArg (fun b => H.app k (b, r)) ha).trans (hεH k r).symm
  obtain ⟨Φ, hΦf, hΦπ⟩ := IsFinalOver.exists_extension (π := vertArrows.π₁ q F (𝟙 N))
    (endsAndLast n) (fun ⟨a, r⟩ => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective r
      fin_cases i
      · exact Or.inl (endSimplex_mem_face.{u} 0 (op ⦋0⦌))
      · exact Or.inr (Or.inr (endSimplex_mem_face.{u} 1 (op ⦋0⦌)))) f H
    (by
      ext k ⟨⟨a, r⟩, h⟩
      change (vertArrows.π₁ q F (𝟙 N)).app k (f.app k ⟨(a, r), h⟩) = H.app k (a, r)
      rcases id h with h' | h'
      · obtain rfl : r = endSimplex k 0 := eq_endSimplex_of_mem_face h'
        rw [hf₀ k _ h h']
        exact (hx₀ k (a, endSimplex k 0)).2.1.trans (hH₀' k a).symm
      · rw [hf' k _ h h']
        rcases id h' with h'' | h''
        · rw [hf₁V k _ h' h'']
          exact (hxV k r).2.1.trans (hVε k a r ((mem_last_iff a).1 h'')).symm
        · obtain rfl : r = endSimplex k 1 := eq_endSimplex_of_mem_face h''
          rw [hf₁₁ k _ h' h'']
          exact (NatTrans.naturality_apply (vertArrows.π₁ q F (𝟙 N)) _ z).trans (hH₁' k a).symm)
    (fun l b _ hb => by
      let last := (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ (Fin.last (l + 1))).op
      have hr : (Δ[1] : SSet.{u}).map last b.2 = endSimplex (op ⦋0⦌) 1 := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        by_contra hne
        refine hb (Or.inl ((stdSimplex.mem_face_iff _ b.2).2 fun j => Finset.mem_singleton.2 ?_))
        have h0 : stdSimplex.asOrderHom b.2 (Fin.last (l + 1)) = 0 :=
          ((by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) _).resolve_right hne
        exact le_antisymm (h0 ▸ (stdSimplex.asOrderHom b.2).monotone (Fin.le_last j))
          (Fin.zero_le _)
      let y := (((A : SSet.{u}).map last b.1, endSimplex (op ⦋0⦌) 1) :
        ((A : SSet.{u}) ⊗ Δ[1]).obj (op ⦋0⦌))
      have hy : y ∈ (QV ⊔ Q₁).obj _ := Or.inr (endSimplex_mem_face 1 _)
      refine Eq.mpr (congrArg (IsFinalOver _) ?_) hz
      refine (congrArg (fun x => f.app _ x) (Subtype.ext (Prod.ext rfl hr) :
        (⟨((A : SSet.{u}) ⊗ Δ[1]).map last b, _⟩ : (endsAndLast n : SSet.{u}).obj _) =
          ⟨y, Or.inr hy⟩)).trans ?_
      rw [hf' _ y (Or.inr hy) hy, hf₁₁ _ y hy (endSimplex_mem_face 1 _)]
      exact InfinityCat.const_app_zero _ _)
  have hΦU : ∀ k x (hx : x ∈ (endsAndLast n).obj k), Φ.app k x = f.app k ⟨x, hx⟩ :=
    fun k x hx => congrArg (fun φ => φ.app k ⟨x, hx⟩) hΦf
  have hΦ₀ : ∀ k a, Φ.app k (a, endSimplex k 0) = s₀.app k (a, endSimplex k 0) := fun k a => by
    have h : ((a, endSimplex k 0) : ((A : SSet.{u}) ⊗ Δ[1]).obj k) ∈ Q₀.obj k :=
      endSimplex_mem_face 0 k
    rw [hΦU k (a, endSimplex k 0) (Or.inl h), hf₀ k (a, endSimplex k 0) (Or.inl h) h]
    rfl
  have hΦV : ∀ k a r, a = (lastConst n).app k a → Φ.app k (a, r) = sV.app k r := fun k a r ha => by
    have h : ((a, r) : ((A : SSet.{u}) ⊗ Δ[1]).obj k) ∈ QV.obj k := (mem_last_iff a).2 ha
    rw [hΦU k (a, r) (Or.inr (Or.inl h)), hf' k (a, r) (Or.inr (Or.inl h)) (Or.inl h),
      hf₁V k (a, r) (Or.inl h) h]
    rfl
  have hΦ₁ : ∀ k a, Φ.app k (a, endSimplex k 1) =
      (vertArrows q F (𝟙 N)).map (SimplexCategory.const k.unop ⦋0⦌ 0).op z := fun k a => by
    have h : ((a, endSimplex k 1) : ((A : SSet.{u}) ⊗ Δ[1]).obj k) ∈ Q₁.obj k :=
      endSimplex_mem_face 1 k
    rw [hΦU k (a, endSimplex k 1) (Or.inr (Or.inr h)),
      hf' k (a, endSimplex k 1) (Or.inr (Or.inr h)) (Or.inr h),
      hf₁₁ k (a, endSimplex k 1) (Or.inr h) h]
    rfl
  refine ⟨Φ ≫ vertArrows.π₀ q F (𝟙 N), vertArrows.arrow Φ, ?_, ?_, ?_, ?_⟩
  · rw [vertArrows.endIncl_zero_arrow, Category.assoc]
  · rw [vertArrows.endIncl_one_arrow, Category.comp_id, hΦπ]
  · intro k a
    refine ⟨(congrArg _ (hΦ₀ k a)).trans (hx₀ k _).1, (congrArg _ (hΦ₁ k a)).trans
      (NatTrans.naturality_apply (vertArrows.π₀ q F (𝟙 N)) _ z), fun s => ⟨?_, ?_⟩⟩
    · refine (har Φ k s _).trans ((congrArg (fun v => α.app k (s, v)) (hΦ₀ k a)).trans ?_)
      exact ((hx₀ k _).2.2 s).trans (hH₀' k a).symm
    · refine (har Φ k s _).trans ((congrArg (fun v => α.app k (s, v)) (hΦ₁ k a)).trans ?_)
      exact (har (SSet.const (X := Δ[0]) z) k s (star k)).symm.trans
        (congrArg (fun φ => φ.app k (s, star k)) hεz)
  · intro k a ha r
    refine ⟨(congrArg _ (hΦV k a r ha)).trans (hxV k r).1, fun s => ?_⟩
    exact (har Φ k s _).trans
      ((congrArg (fun v => α.app k (s, v)) (hΦV k a r ha)).trans ((hxV k r).2.2 s))

/-- The third vertex chart of a composite: the first arrow up to a point, then the second. -/
abbrev joinLevel : (Δ[1] ⊗ Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun w => if w.2 = 0 then 0 else if w.2 = 1 then w.1 else 1, by
    have : ∀ a a' : Fin 2, ∀ b b' : Fin 3, a ≤ a' → b ≤ b' →
        (if b = 0 then (0 : Fin 2) else if b = 1 then a else 1) ≤
          (if b' = 0 then 0 else if b' = 1 then a' else 1) := by decide
    exact fun x y h => this _ _ _ _ h.1 h.2⟩

/-- The chart on the first and the second edge of the triangle, and at the ends. -/
theorem joinLevel_eq : ∀ {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k)
    (w : (Δ[2] : SSet.{u}).obj k),
    (w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      joinLevel.app k (t, w) = intervalMin.app k ((stdSimplex.σ (n := 1) 1).app k w, t) ∧
      joinLevel.app k (endSimplex k 0, w) = endSimplex k 0 ∧
      joinLevel.app k (endSimplex k 1, w) = (stdSimplex.σ (n := 1) 1).app k w) ∧
    (w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      joinLevel.app k (t, w) = intervalMax.app k (t, (stdSimplex.σ (n := 1) 0).app k w) ∧
      joinLevel.app k (endSimplex k 1, w) = endSimplex k 1 ∧
      intervalMax.app k (endSimplex k 1, (stdSimplex.σ (n := 1) 0).app k w) = endSimplex k 1) := by
  rintro ⟨⟨l⟩⟩ t w
  have h₁ : ∀ a : Fin 2, ∀ b : Fin 3, b ∈ ({0, 1} : Finset (Fin 3)) →
      ((if b = 0 then (0 : Fin 2) else if b = 1 then a else 1) = min (Fin.predAbove 1 b) a) ∧
      ((if b = 0 then (0 : Fin 2) else if b = 1 then 0 else 1) = 0) ∧
      ((if b = 0 then (0 : Fin 2) else if b = 1 then 1 else 1) = Fin.predAbove 1 b) := by decide
  have h₂ : ∀ a : Fin 2, ∀ b : Fin 3, b ∈ ({1, 2} : Finset (Fin 3)) →
      ((if b = 0 then (0 : Fin 2) else if b = 1 then a else 1) = max a (Fin.predAbove 0 b)) ∧
      ((if b = 0 then (0 : Fin 2) else if b = 1 then 1 else 1) = 1) ∧
      (max 1 (Fin.predAbove 0 b) = (1 : Fin 2)) := by decide
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h := fun i => h₁ (stdSimplex.asOrderHom t i) _ ((stdSimplex.mem_face_iff _ w).1 hw i)
    exact ⟨SSet.stdSimplex.ext _ _ fun i => (h i).1, SSet.stdSimplex.ext _ _ fun i => (h i).2.1,
      SSet.stdSimplex.ext _ _ fun i => (h i).2.2⟩
  · have h := fun i => h₂ (stdSimplex.asOrderHom t i) _ ((stdSimplex.mem_face_iff _ w).1 hw i)
    exact ⟨SSet.stdSimplex.ext _ _ fun i => (h i).1, SSet.stdSimplex.ext _ _ fun i => (h i).2.1,
      SSet.stdSimplex.ext _ _ fun i => (h i).2.2⟩

/-- **The composed arrows**: a square followed by the rest of the arrows gives arrows to `d`,
which are the given ones at the first end and constant at the last vertex and the second end. -/
theorem exists_composite [Quasicategory N] {n : ℕ} (d : N _⦋0⦌)
    (H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ N) (ε : Δ[1] ⟶ N)
    (W : Δ[1] ⊗ ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⟶ N)
    (hH₁ : ι₁ ≫ H = SSet.const d)
    (hε : lift (SSet.const (boundaryVertex n (Fin.last (n + 1)))) (𝟙 Δ[1]) ≫ H = ε)
    (hW₁ : endIncl 1 _ ≫ W = H)
    (hW : ∀ k (a : (∂Δ[n + 1] : SSet.{u}).obj k) s,
      W.app k (s, (a, endSimplex k 0)) = H.app k (a, endSimplex k 0) ∧
        W.app k (s, (a, endSimplex k 1)) = ε.app k s)
    (hWV : ∀ k (a : (∂Δ[n + 1] : SSet.{u}).obj k), a = (lastConst n).app k a → ∀ r s,
      W.app k (s, (a, r)) = ε.app k (intervalMin.app k (s, r))) :
    ∃ R : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ N,
      ι₀ ≫ R = endIncl 0 _ ≫ W ∧ ι₁ ≫ R = SSet.const d ∧
      (∀ k a r, R.app k ((a, endSimplex k 0), r) = H.app k (a, r)) ∧
      (∀ k a r, R.app k ((a, endSimplex k 1), r) = ε.app k r) ∧
      ∀ k a, a = (lastConst n).app k a → ∀ t r, R.app k ((a, t), r) = ε.app k r := by
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let pm : (A : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  have hεH : ∀ k a r, a = (lastConst n).app k a → H.app k (a, r) = ε.app k r := fun k a r ha =>
    (congrArg (fun b => H.app k (b, r)) ha).trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ N => φ.app k r) hε)
  have hH₁' : ∀ k a, H.app k (a, endSimplex k 1) =
      N.map (SimplexCategory.const k.unop ⦋0⦌ 0).op d := fun k a =>
    congrArg (fun φ : (A : SSet.{u}) ⟶ N => φ.app k a) hH₁
  have hε₁ : ∀ k, ε.app k (endSimplex k 1) = N.map (SimplexCategory.const k.unop ⦋0⦌ 0).op d :=
    fun k => (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ N => φ.app k (endSimplex k 1)) hε).symm.trans
      (hH₁' k _)
  have hW₁' : ∀ k (x : ((A : SSet.{u}) ⊗ Δ[1]).obj k), W.app k (endSimplex k 1, x) = H.app k x :=
    fun k x => congrArg (fun φ => φ.app k x) hW₁
  let T := ((A : SSet.{u}) ⊗ Δ[1] : SSet.{u})
  let f₀₁ : T ⊗ Δ[2] ⟶ N := lift (snd _ _ ≫ stdSimplex.σ 1) (fst _ _) ≫ W
  let f₁₂ : T ⊗ Δ[2] ⟶ N :=
    lift (fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ stdSimplex.σ 0) ≫ intervalMax) ≫ H
  let fH : T ⊗ Δ[2] ⟶ N :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ joinLevel) ≫ H
  let fε : T ⊗ Δ[2] ⟶ N := lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ joinLevel ≫ ε
  let P₀₁ : (T ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let P₁₂ : (T ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let E₀ : (T ⊗ Δ[2]).Subcomplex :=
    ((stdSimplex.face {0} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd _ _)).preimage (fst _ _)
  let EV : (T ⊗ Δ[2]).Subcomplex :=
    ((((stdSimplex.face {Fin.last (n + 1)}).preimage A.ι).preimage (fst _ _)) ⊔
      (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd (A : SSet.{u}) Δ[1])
        ).preimage (fst _ _)
  have hmid : ∀ (k : SimplexCategoryᵒᵖ) (w : (Δ[2] : SSet.{u}).obj k),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k →
      (stdSimplex.σ (n := 1) 1).app k w = endSimplex k 1 ∧
        (stdSimplex.σ (n := 1) 0).app k w = endSimplex k 0 := by
    rintro ⟨⟨l⟩⟩ w hw hw'
    have h : ∀ b : Fin 3, b ∈ ({0, 1} : Finset (Fin 3)) → b ∈ ({1, 2} : Finset (Fin 3)) →
        Fin.predAbove 1 b = (1 : Fin 2) ∧ Fin.predAbove 0 b = (0 : Fin 2) := by decide
    have h' := fun i => h _ ((stdSimplex.mem_face_iff _ w).1 hw i)
      ((stdSimplex.mem_face_iff _ w).1 hw' i)
    exact ⟨SSet.stdSimplex.ext _ _ fun i => (h' i).1, SSet.stdSimplex.ext _ _ fun i => (h' i).2⟩
  have hmax₀ : ∀ (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k),
      intervalMax.app k (t, endSimplex k 0) = t := by
    rintro ⟨⟨l⟩⟩ t
    exact SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.zero_le (stdSimplex.asOrderHom t i))
  obtain ⟨g, hg₀₁, hg₁₂⟩ := exists_glue P₀₁ P₁₂ (P₀₁ ⊔ P₁₂) le_rfl (P₀₁.ι ≫ f₀₁) (P₁₂.ι ≫ f₁₂)
    (by
      rintro k ⟨⟨a, t⟩, w⟩ h₁ h₂
      change W.app k ((stdSimplex.σ (n := 1) 1).app k w, (a, t)) =
        H.app k (a, intervalMax.app k (t, (stdSimplex.σ (n := 1) 0).app k w))
      rw [(hmid k w h₁ h₂).1, (hmid k w h₁ h₂).2, hmax₀]
      exact hW₁' k (a, t))
  obtain ⟨e, he₀, heV⟩ := exists_glue E₀ EV (E₀ ⊔ EV) le_rfl (E₀.ι ≫ fH) (EV.ι ≫ fε) (by
    rintro k ⟨⟨a, t⟩, w⟩ h₀ hV
    change H.app k (a, joinLevel.app k (t, w)) = ε.app k (joinLevel.app k (t, w))
    rcases hV with h | h
    · exact hεH k a _ ((mem_last_iff a).1 h)
    · exfalso
      obtain ⟨⟨l⟩⟩ := k
      have := congrArg (fun r => stdSimplex.asOrderHom r 0)
        ((eq_endSimplex_of_mem_face h₀).symm.trans (eq_endSimplex_of_mem_face h))
      exact absurd (this : (0 : Fin 2) = 1) Fin.zero_ne_one)
  let V : T.Subcomplex := endsAndLast n
  obtain ⟨f, hfE, hf⟩ := exists_glue (E₀ ⊔ EV) (P₀₁ ⊔ P₁₂) (V.unionProd Λ[2, 1]) (by
      intro k x hx
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · refine Or.inr ?_
        rw [← horn₂₁.sq.sup_eq] at h
        exact h.imp id id
      · exact Or.inl (h.imp id id)) e g (by
    rintro k ⟨⟨a, t⟩, w⟩ hE hP
    rcases id hP with hw | hw
    · refine Eq.trans ?_ (hg₀₁ k _ hP hw).symm
      change _ = W.app k ((stdSimplex.σ (n := 1) 1).app k w, (a, t))
      rcases id hE with h | h
      · rw [he₀ k _ hE h]
        obtain rfl : t = endSimplex k 0 := eq_endSimplex_of_mem_face h
        change H.app k (a, joinLevel.app k (endSimplex k 0, w)) = _
        rw [((joinLevel_eq (endSimplex k 0) w).1 hw).2.1, (hW k a _).1]
      · rw [heV k _ hE h]
        change ε.app k (joinLevel.app k (t, w)) = _
        rcases id h with h' | h'
        · rw [((joinLevel_eq t w).1 hw).1, hWV k a ((mem_last_iff a).1 h') t]
        · obtain rfl : t = endSimplex k 1 := eq_endSimplex_of_mem_face h'
          rw [((joinLevel_eq (endSimplex k 1) w).1 hw).2.2, (hW k a _).2]
    · refine Eq.trans ?_ (hg₁₂ k _ hP hw).symm
      change _ = H.app k (a, intervalMax.app k (t, (stdSimplex.σ (n := 1) 0).app k w))
      rw [← ((joinLevel_eq t w).2 hw).1]
      rcases id hE with h | h
      · rw [he₀ k _ hE h]
        rfl
      · rw [heV k _ hE h]
        change ε.app k (joinLevel.app k (t, w)) = _
        rcases id h with h' | h'
        · exact (hεH k a _ ((mem_last_iff a).1 h')).symm
        · obtain rfl : t = endSimplex k 1 := eq_endSimplex_of_mem_face h'
          rw [((joinLevel_eq (endSimplex k 1) w).2 hw).2.1, hε₁, hH₁'])
  obtain ⟨U, hU⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι V
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) f
  have hmem : ∀ k (x : (T ⊗ Δ[2]).obj k) (hx : x ∈ (V.unionProd Λ[2, 1]).obj k),
      U.app k x = f.app k ⟨x, hx⟩ :=
    fun k x hx => congrArg (fun φ => φ.app k ⟨x, hx⟩) hU
  let δ := fun (k : SimplexCategoryᵒᵖ) (r : (Δ[1] : SSet.{u}).obj k) =>
    (stdSimplex.δ (n := 1) 1).app k r
  have hδ : ∀ (k : SimplexCategoryᵒᵖ),
      (δ k (endSimplex k 0) ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj k ∧
        (stdSimplex.σ (n := 1) 1).app k (δ k (endSimplex k 0)) = endSimplex k 0) ∧
      δ k (endSimplex k 1) ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj k ∧
      (∀ t, intervalMax.app k (t, (stdSimplex.σ (n := 1) 0).app k (δ k (endSimplex k 1))) =
        endSimplex k 1) ∧
      ∀ t r, joinLevel.app k (t, δ k r) = r := by
    rintro ⟨⟨l⟩⟩
    have h : ∀ a r : Fin 2, (if (1 : Fin 3).succAbove r = 0 then (0 : Fin 2)
        else if (1 : Fin 3).succAbove r = 1 then a else 1) = r := by decide
    refine ⟨⟨(stdSimplex.mem_face_iff _ _).2 fun _ =>
        (by decide : (1 : Fin 3).succAbove 0 ∈ ({0, 1} : Finset (Fin 3))),
      SSet.stdSimplex.ext _ _ fun _ =>
        (by decide : Fin.predAbove 1 ((1 : Fin 3).succAbove 0) = (0 : Fin 2))⟩,
      (stdSimplex.mem_face_iff _ _).2 fun _ =>
        (by decide : (1 : Fin 3).succAbove 1 ∈ ({1, 2} : Finset (Fin 3))),
      fun t => SSet.stdSimplex.ext _ _ fun i => ?_,
      fun t r => SSet.stdSimplex.ext _ _ fun i => h _ _⟩
    exact (by decide : ∀ a : Fin 2, max a (Fin.predAbove 0 ((1 : Fin 3).succAbove 1)) = 1) _
  have hval : ∀ k (x : T.obj k) r (hx : x ∈ V.obj k) (hE : (x, δ k r) ∈ (E₀ ⊔ EV).obj k),
      U.app k (x, δ k r) = e.app k ⟨(x, δ k r), hE⟩ := fun k x r hx hE => by
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] (x, δ k r)).2 (Or.inr hx)
    rw [hmem k (x, δ k r) hq, hfE k (x, δ k r) hq hE]
  refine ⟨T ◁ stdSimplex.δ 1 ≫ U, ?_, ?_, fun k a r => ?_, fun k a r => ?_,
    fun k a ha t r => ?_⟩
  · ext k x
    change U.app k (x, δ k (endSimplex k 0)) = W.app k (endSimplex k 0, x)
    have hw := (hδ k).1.1
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] (x, δ k (endSimplex k 0))).2
      (Or.inl (horn₂₁.sq.le₂₄ _ hw))
    have hP : (x, δ k (endSimplex k 0)) ∈ P₀₁.obj k := hw
    rw [hmem k (x, δ k (endSimplex k 0)) hq, hf k (x, δ k (endSimplex k 0)) hq (Or.inl hP),
      hg₀₁ k (x, δ k (endSimplex k 0)) (Or.inl hP) hP]
    exact congrArg (fun s => W.app k (s, x)) (hδ k).1.2
  · ext k ⟨a, t⟩
    change U.app k ((a, t), δ k (endSimplex k 1)) = _
    have hw := (hδ k).2.1
    have hq := (Subcomplex.mem_unionProd_iff V Λ[2, 1] ((a, t), δ k (endSimplex k 1))).2
      (Or.inl (horn₂₁.sq.le₃₄ _ hw))
    have hP : ((a, t), δ k (endSimplex k 1)) ∈ P₁₂.obj k := hw
    rw [hmem k ((a, t), δ k (endSimplex k 1)) hq,
      hf k ((a, t), δ k (endSimplex k 1)) hq (Or.inr hP),
      hg₁₂ k ((a, t), δ k (endSimplex k 1)) (Or.inr hP) hP]
    exact (congrArg (fun s => H.app k (a, s)) ((hδ k).2.2.1 t)).trans (hH₁' k a)
  · change U.app k ((a, endSimplex k 0), δ k r) = _
    have hE : ((a, endSimplex k 0), δ k r) ∈ E₀.obj k := endSimplex_mem_face 0 k
    rw [hval k (a, endSimplex k 0) r (Or.inl (endSimplex_mem_face 0 k)) (Or.inl hE),
      he₀ k ((a, endSimplex k 0), δ k r) (Or.inl hE) hE]
    exact congrArg (fun s => H.app k (a, s)) ((hδ k).2.2.2 _ r)
  · change U.app k ((a, endSimplex k 1), δ k r) = _
    have hE : ((a, endSimplex k 1), δ k r) ∈ EV.obj k := Or.inr (endSimplex_mem_face 1 k)
    rw [hval k (a, endSimplex k 1) r (Or.inr (Or.inr (endSimplex_mem_face 1 k))) (Or.inr hE),
      heV k ((a, endSimplex k 1), δ k r) (Or.inr hE) hE]
    exact congrArg (ε.app k) ((hδ k).2.2.2 _ r)
  · change U.app k ((a, t), δ k r) = _
    have hE : ((a, t), δ k r) ∈ EV.obj k := Or.inl ((mem_last_iff a).2 ha)
    rw [hval k (a, t) r (Or.inr (Or.inl ((mem_last_iff a).2 ha))) (Or.inr hE),
      heV k ((a, t), δ k r) (Or.inr hE) hE]
    exact congrArg (ε.app k) ((hδ k).2.2.2 _ r)

/-- **An arrow that is final over its target is final among all arrows to it.** -/
theorem exists_isStronglyFinal_of_isFinalOver [Quasicategory M] [Quasicategory N]
    (hz : IsFinalOver (vertArrows.π₁ q F (𝟙 N)) z) :
    ∃ v : (overObjects F ((vertArrows.π₁ q F (𝟙 N)).app _ z)) _⦋0⦌,
      IsStronglyFinal v ∧ (overObjects.base _ _).app _ v = (vertArrows.π₀ q F (𝟙 N)).app _ z ∧
      overObjects.homotopy (SSet.yonedaEquiv.symm v) =
        lift (snd _ _) (fst _ _) ≫ vertArrows.arrow (SSet.const (X := Δ[0]) z) := by
  let d := (vertArrows.π₁ q F (𝟙 N)).app _ z
  let m := (vertArrows.π₀ q F (𝟙 N)).app _ z
  let εz : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ N :=
    lift (snd _ _) (fst _ _) ≫ vertArrows.arrow (SSet.const (X := Δ[0]) z)
  let ε : Δ[1] ⟶ N := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    vertArrows.arrow (SSet.const (X := Δ[0]) z)
  have hεz : vertArrows.arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ ε := by
    ext k ⟨s, w⟩
    exact congrArg (fun w' => (vertArrows.arrow (SSet.const (X := Δ[0]) z)).app k (s, w'))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have hε₀ : ι₀ ≫ εz = SSet.const m ≫ F := by
    rw [show ι₀ ≫ εz = endIncl 0 _ ≫ vertArrows.arrow (SSet.const (X := Δ[0]) z) from rfl,
      vertArrows.endIncl_zero_arrow]
    simp only [← Category.assoc, const_comp, m]
  have hε₁ : ι₁ ≫ εz = SSet.const d := by
    rw [show ι₁ ≫ εz = endIncl 1 _ ≫ vertArrows.arrow (SSet.const (X := Δ[0]) z) from rfl,
      vertArrows.endIncl_one_arrow, Category.comp_id, const_comp]
  let vm : (Δ[0] : SSet.{u}) ⟶ overObjects F d :=
    overObjects.mk (SSet.const m) εz hε₀ hε₁
  let v := SSet.yonedaEquiv vm
  refine ⟨v, ?_, ?_, ?_⟩
  rotate_left
  · rw [← SSet.yonedaEquiv_comp, overObjects.mk_base]
    exact SSet.yonedaEquiv_const _
  · rw [Equiv.symm_apply_apply, overObjects.homotopy_mk]
  intro n σ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let pm : (A : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let g : (A : SSet.{u}) ⟶ M := σ ≫ overObjects.base F d
  let H : (A : SSet.{u}) ⊗ Δ[1] ⟶ N := overObjects.homotopy σ
  have hlast : SSet.yonedaEquiv.symm pm ≫ σ = vm := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hσ
  have hε : lift (SSet.const pm) (𝟙 Δ[1]) ≫ H = ε := by
    have h : SSet.yonedaEquiv.symm pm ▷ Δ[1] ≫ H = εz := by
      rw [← overObjects.homotopy_comp, hlast, overObjects.homotopy_mk]
    have h' := congrArg (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ ·) h
    rw [SSet.yonedaEquiv_symm_zero] at h'
    refine Eq.trans ?_ (h'.trans rfl)
    rfl
  have hg : g.app _ pm = m := by
    change (overObjects.base F d).app _ (σ.app _ pm) = m
    rw [hσ, ← SSet.yonedaEquiv_comp, overObjects.mk_base]
    exact SSet.yonedaEquiv_const _
  obtain ⟨G, W, hW₀, hW₁, hGW, hGWV⟩ := exists_factorisation z hz g H ε
    (overObjects.ι₀_homotopy σ) (overObjects.ι₁_homotopy σ) hg hε hεz
  obtain ⟨R, hR₀, hR₁, hR₀', hR₁', hRV⟩ := exists_composite d H ε W (overObjects.ι₁_homotopy σ) hε
    hW₁ (fun k a => (hGW k a).2.2) fun k a ha r s => (hGWV k a ha r).2 s
  let Sh : (A : SSet.{u}) ⊗ Δ[1] ⟶ overObjects F d := overObjects.mk G R (hR₀.trans hW₀) hR₁
  have hS₀ : ι₀ ≫ Sh = σ := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base]
      ext k a
      exact (hGW k a).1
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      ext k ⟨a, r⟩
      exact hR₀' k a r
  have key : ∀ {T : SSet.{u}} (i : T ⟶ (A : SSet.{u}) ⊗ Δ[1]),
      (∀ k x, G.app k (i.app k x) = M.map (SimplexCategory.const k.unop ⦋0⦌ 0).op m ∧
        ∀ r, R.app k (i.app k x, r) = ε.app k r) → i ≫ Sh = SSet.const v := fun {T} i hi => by
    rw [show (SSet.const v : T ⟶ overObjects F d) =
      stdSimplex.isTerminalObj₀.from T ≫ vm from by
        rw [← SSet.yonedaEquiv.symm_apply_apply vm, SSet.yonedaEquiv_symm_zero, comp_const]]
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, overObjects.mk_base, overObjects.mk_base]
      ext k x
      exact (hi k x).1
    · rw [overObjects.homotopy_comp, overObjects.homotopy_comp, overObjects.homotopy_mk,
        overObjects.homotopy_mk]
      ext k ⟨x, r⟩
      exact ((hi k x).2 r).trans
        (congrArg (fun φ => φ.app k (r, (stdSimplex.isTerminalObj₀.from T).app k x)) hεz).symm
  have hS₁ : ι₁ ≫ Sh = A.ι ≫ SSet.const v := by
    rw [comp_const]
    exact key ι₁ fun k a => ⟨(hGW k a).2.1, fun r => hR₁' k a r⟩
  have := quasicategory_overObjects F d
  obtain ⟨K, hK, -⟩ := exists_cylinder_extension A
    (fun x => by simp [A, boundary_obj_eq_univ]) Sh (SSet.const v) hS₁ fun l b _ hb => by
    have hw : ((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ (Fin.last (l + 1))).op
        b) = pm.1 := by
      have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hb h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      refine SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _) ?_
      exact hi.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i))
    have hw' : (⟨_, by simp [A, boundary_obj_eq_univ]⟩ : (A : SSet.{u}) _⦋0⦌) = pm :=
      Subtype.ext hw
    refine ⟨(Edge.InvStruct.invStructId v).ofEq ?_⟩
    rw [hw', key (lift (SSet.const pm) (𝟙 Δ[1])) fun k x =>
      ⟨(hGWV k _ rfl x).1, fun r => hRV k _ rfl x r⟩, Edge.id_edge]
    change _ = SSet.yonedaEquiv (SSet.const v)
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (overObjects F d).map f.op v) (Subsingleton.elim _ _)
  refine ⟨ι₀ ≫ K, ?_⟩
  rw [← hS₀, ← hK]
  rfl

end LanglandsTheory.Sections

end
