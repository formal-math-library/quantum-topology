/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FurtherTheory.GraphHQFT.ToFilling

/-!
# Images of fillings with their arcs named by the inputs

An embedding of upright `G`-graphs carries the filling made from a system of tracks of the first
graph into that made from a system of the second, if the tracks, colours and morphisms correspond.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.graphImage`: the image for corresponding systems.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.exists_graphImage`: an embedding of
  coloured graphs restricts every system of tracks of the large graph to one of the small graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Objects

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

theorem tensorIso_refl {n : ℕ} (Y : Fin n → C) :
    tensorIso (𝟭 C) rfl (fun i => Iso.refl (Y i)) = Iso.refl (tensorObj Y) := by
  induction n with
  | zero => ext; simp [tensorIso]; rfl
  | succ n ih =>
    have h := ih fun i => Y i.succ
    ext
    refine (congrArg (fun e => (Iso.refl (Y 0) ⊗ᵢ e).hom ≫ _) h).trans ?_
    simp only [tensorIso_hom, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
    exact Category.comp_id _

theorem exists_tensorIso_eq {m n : ℕ} (h : m = n) {Y : Fin m → C} {Z : Fin n → C}
    (f : ∀ i, Y i ≅ (𝟭 C).obj (Z (i.cast h))) (hf : ∀ i, ∃ e, f i = eqToIso e) :
    ∃ e, tensorIso (𝟭 C) h f = eqToIso e := by
  subst h
  choose e he using hf
  obtain rfl : Y = Z := funext e
  obtain rfl : f = fun i => Iso.refl (Y i) := funext he
  exact ⟨rfl, tensorIso_refl Y⟩

variable [Preadditive C] [Linear k C] (S : BraidedGCrossed k G C)

theorem rowIso_eqToIso {ι : Type} (V : ι → C) : ∀ {m n : ℕ} (h : m = n) {Y : Fin m → C}
    {l : Fin n → G × ι} (f : ∀ i, Y i = (S.action.F (l (i.cast h)).1).obj (V (l (i.cast h)).2)),
    ∃ e, rowIso S V h (fun i => eqToIso (f i)) = eqToIso e
  | 0, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | m + 1, n + 1, h, Y, l, f => by
    obtain ⟨e, he⟩ := rowIso_eqToIso V (Nat.succ.inj h) (Y := fun i => Y i.succ)
      (l := fun i => l i.succ) fun i => f i.succ
    have key : ∀ {A B A' B' D : C} (a : A = A') (b : B = B') (d : A' ⊗ B' = D),
        (eqToIso a ⊗ᵢ eqToIso b) ≪≫ eqToIso d = eqToIso ((congrArg₂ (· ⊗ ·) a b).trans d) := by
      rintro A B _ _ _ rfl rfl rfl
      ext
      simp
    exact ⟨_, (congrArg (fun i => (eqToIso (f 0) ⊗ᵢ i) ≪≫ _) he).trans (key _ _ _)⟩

omit [Preadditive C] in
theorem exists_signedIso_eq [RightRigidCategory C] {Y Z : C} {f : Y ≅ (𝟭 C).obj Z}
    (hf : ∃ e, f = eqToIso e) {ε ε' : Bool} (h : ε = ε') (hε : ε = true) :
    ∃ e, signedIso (𝟭 C) f h = eqToIso e := by
  subst h hε
  exact hf

end Objects

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Embedding

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (hτ : ∀ r, τ' (F.arc r) = (τ r).cast rfl (F.map_arc rfl)) (hU : ∀ r, U' (F.arc r) = U r)
  {c : Fin P.graph.coupons} {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {σ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c))))}
  (hσ : σ' = σ.cast rfl (F.map_coupon rfl)) (top : Bool)

/-- In an upright graph equal colours are compared by equalities. -/
theorem exists_systemIso_eq (hQ : Q.graph.IsUpright) :
    ∃ e, systemIso (φ := φ) (S := S) F hτ (fun r => eqToIso (hU r)) hσ top = eqToIso e := by
  refine exists_tensorIso_eq _ _ fun i => exists_signedIso_eq ?_ _ ?_
  · have key : ∀ {a b : G} (h : a = b) {A B D : C} (f : A = B) (g : B = D),
        ∃ e, (S.action.congrIso h).app A ≪≫ (S.action.F b).mapIso (eqToIso f ≪≫ eqToIso g) =
          eqToIso e := by
      rintro a _ rfl A _ _ rfl rfl
      exact ⟨rfl, by ext; simp [GroupAction.congrIso]⟩
    exact key _ _ _
  · rw [hQ.end_eq (List.get_mem (Q.graph.legs (F.coupon c) top) i)]
    cases top <;> rfl

end Embedding

namespace MappedGraph

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)

/-- Arcs at corresponding places of the coupons correspond. -/
theorem Embedding.legEquiv_eq (hP : P.graph.IsUpright) (hQ : Q.graph.IsUpright) (top : Bool)
    (a : (c : Fin P.graph.coupons) × Fin (P.graph.legs c top).length) :
    hQ.legEquiv top ⟨F.coupon a.1, a.2.cast (F.length_eq a.1 top).symm⟩ =
      F.arc (hP.legEquiv top a) :=
  congrArg Prod.fst (F.get_eq a.1 top _)

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r)))
  {T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))} (hT : ∀ c, .mk (T c) = σ c)
  {U : Fin P.graph.arcs → C} (hU : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r))
  (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true) (hP : P.IsFilling)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {A' : ∀ r, Path x (Q.map (Q.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA' : ∀ r, .mk (A' r) = (τ' r).trans (.mk (startPath r)))
  {T' : ∀ c, Path x (Q.map (Q.graph.copy (.inr c)))} (hT' : ∀ c, .mk (T' c) = σ' c)
  {U' : Fin Q.graph.arcs → C} (hU' : ∀ r, S.grading.component (imageDegree φ (τ' r)) (U' r))
  (m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true)
  (hQ : Q.IsFilling)

/-- **The image of a filling with its arcs named by the inputs.** -/
def Embedding.graphImage (hAA : ∀ r s, A' (F.arc r) s = A r s)
    (hTT : ∀ c s, T' (F.coupon c) s = T c s) (hUU : ∀ r, U' (F.arc r) = U r)
    (hmm : ∀ c, ∃ h h', m' (F.coupon c) = eqToHom h ≫ m c ≫ eqToHom h') :
    (toFilling hA hT φ hU m hP).GraphImage (toFilling hA' hT' φ hU' m' hQ) j where
  index := F.coupon
  index_injective := F.injective_coupon
  size_eq c := (F.length_eq c false).symm
  perm_eq a := by
    refine hQ.2.perm.symm.injective ((hQ.2.legEquiv false).injective ?_)
    obtain ⟨⟨c, i⟩, rfl⟩ := hP.2.perm.symm.surjective a
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (P.graph.legs c true).length, i'.cast (hP.2.2 c).1 = i :=
      ⟨i.cast (hP.2.2 c).1.symm, rfl⟩
    refine (congrArg (hQ.2.legEquiv false) (hQ.2.perm.symm_apply_apply _)).trans ?_
    refine (F.legEquiv_eq hP.2 hQ.2 false _).trans ?_
    rw [hP.2.legEquiv_false_perm_symm]
    have h := (F.legEquiv_eq hP.2 hQ.2 true ⟨c, i⟩).symm.trans
      (hQ.2.legEquiv_false_perm_symm (F.coupon c) (i.cast (F.length_eq c true).symm)).symm
    refine h.trans (congrArg (fun b => hQ.2.legEquiv false (hQ.2.perm.symm b)) ?_)
    exact congrArg (fun b : (c : Fin P.graph.coupons) × Fin (P.graph.legs c false).length =>
      (⟨F.coupon b.1, b.2.cast (F.length_eq b.1 false).symm⟩ :
        (c : Fin Q.graph.coupons) × Fin (Q.graph.legs c false).length))
      (hP.2.perm.apply_symm_apply ⟨c, i.cast (hP.2.2 c).1⟩).symm
  coupon_eq := F.coupon_eq
  arc_eq a p hp := by
    refine Eq.trans ?_ (F.arc_eq _ p hp)
    exact congrArg (fun r => Q.graph.arc r p) (F.legEquiv_eq hP.2 hQ.2 false a)
  map_eq w h h' := F.map_eq _ _ rfl
  arcTrack_eq a s := by
    refine Eq.trans ?_ (hAA _ s)
    have key : ∀ r r', r = r' → A' r s = A' r' s := by rintro r _ rfl; rfl
    exact key _ _ (F.legEquiv_eq hP.2 hQ.2 false a)
  couponTrack_eq := hTT
  colour_eq a := by
    refine Eq.trans ?_ (hUU _)
    exact congrArg U' (F.legEquiv_eq hP.2 hQ.2 false a)
  hom_eq c := by
    obtain ⟨h, h', e⟩ := hmm c
    obtain ⟨e₁, h₁⟩ : ∃ e, inputsIso (S := S) (τ := τ) hP.2 σ φ U c = eqToIso e :=
      rowIso_eqToIso ..
    obtain ⟨e₂, h₂⟩ : ∃ e, outputsIso (S := S) (τ := τ) hP.2 σ φ U c = eqToIso e :=
      rowIso_eqToIso ..
    obtain ⟨e₃, h₃⟩ : ∃ e, inputsIso (S := S) (τ := τ') hQ.2 σ' φ U' (F.coupon c) = eqToIso e :=
      rowIso_eqToIso ..
    obtain ⟨e₄, h₄⟩ : ∃ e, outputsIso (S := S) (τ := τ') hQ.2 σ' φ U' (F.coupon c) = eqToIso e :=
      rowIso_eqToIso ..
    have h₅ : (toFilling hA' hT' φ hU' m' hQ).colouring.hom (F.coupon c) =
        eqToHom e₃.symm ≫ (eqToHom h ≫ m c ≫ eqToHom h') ≫ eqToHom e₄ := by
      refine Eq.trans (congrArg₂ (fun i o => Iso.inv i ≫ m' (F.coupon c) ≫ Iso.hom o) h₃ h₄) ?_
      rw [e]
      rfl
    have h₆ : (toFilling hA hT φ hU m hP).colouring.hom c =
        eqToHom e₁.symm ≫ m c ≫ eqToHom e₂ :=
      congrArg₂ (fun i o => Iso.inv i ≫ m c ≫ Iso.hom o) h₁ h₂
    have key : ∀ {A B A' B' D D' E E' : C} (m : A ⟶ B) (p : D = A') (h : A' = A) (h' : B = B')
        (q : B' = D') (p' : D = E) (a : E = A) (b : B = E') (q' : E' = D'),
        eqToHom p ≫ (eqToHom h ≫ m ≫ eqToHom h') ≫ eqToHom q =
          eqToHom p' ≫ (eqToHom a ≫ m ≫ eqToHom b) ≫ eqToHom q' := by
      rintro A B _ _ _ _ _ _ m rfl rfl rfl rfl p' a b q'
      obtain rfl := p'
      obtain rfl := q'
      simp
    refine ⟨e₃.symm.trans (h.trans e₁), e₂.symm.trans (h'.trans e₄), h₅.trans ?_⟩
    rw [h₆]
    exact key _ _ _ _ _ _ _ _ _

end MappedGraph

open MappedGraph

/-- **An embedding of coloured graphs carries one filling into another**, for any system of tracks
of the second and the restricted system of the first. -/
theorem ColouredMappedGraph.Embedding.exists_graphImage {P Q : ColouredMappedGraph S φ}
    {j : P.space.W → Q.space.W} (E : P.Embedding Q j) (hP : P.IsFilling) (hQ : Q.IsFilling)
    {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))}
    {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
    {A' : ∀ r, Path x (Q.map (Q.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
    (hA' : ∀ r, .mk (A' r) = (τ' r).trans (.mk (startPath r)))
    {T' : ∀ c, Path x (Q.map (Q.graph.copy (.inr c)))} (hT' : ∀ c, .mk (T' c) = σ' c)
    {U' : Fin Q.graph.arcs → C} (hU' : ∀ r, S.grading.component (imageDegree φ (τ' r)) (U' r))
    (m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true)
    (f' : Q.colouring.Frame τ' U' σ' m') :
    ∃ (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
      (σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c))))
      (A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true))))
      (hA : ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r)))
      (T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))) (hT : ∀ c, .mk (T c) = σ c)
      (U : Fin P.graph.arcs → C) (hU : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r))
      (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)
      (_ : P.colouring.Frame τ U σ m)
      (F : (toFilling hA hT φ hU m hP).GraphImage (toFilling hA' hT' φ hU' m' hQ) j),
      F.index = E.coupon := by
  have hs : ∀ r, P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)) =
      Q.map (Q.graph.copyPoint (.inl (E.arc r)) (RibbonGraph.endPlace true)) := fun r =>
    (E.map_eq _ _ (E.copyPoint_eq (.inl r) _)).symm
  refine ⟨_, _, fun r => (A' (E.arc r)).cast rfl (hs r), fun r => ?_,
    fun c => (T' (E.coupon c)).cast rfl (E.map_coupon rfl).symm, fun c => ?_, _, fun r => ?_, _,
    E.pullFrame f', E.toGraphEmbedding.graphImage _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) fun c => ?_, rfl⟩
  · refine Eq.trans ?_ (cast_trans (E.map_arc rfl).symm (hs r) (τ' (E.arc r))
      (startPath (E.arc r)) (startPath r) fun s => (E.map_eq _ _ ?_).symm).symm
    · rw [← hA']
      rfl
    · exact E.copyPath_eq (.inl r) _ _ s
  · rw [← hT']
    rfl
  · have h := E.imageDegree_cast (φ := φ) rfl
      ((τ' (E.arc r)).cast rfl (E.map_arc (r := r) rfl).symm)
    rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h
    exact h ▸ hU' (E.arc r)
  · have key : ∀ {A B A' B' : C} (m : A ⟶ B) (i : A ≅ A') (o : B ≅ B') (_ : ∃ e, i = eqToIso e)
        (_ : ∃ e, o = eqToIso e), ∃ h h', m = eqToHom h ≫ (i.inv ≫ m ≫ o.hom) ≫ eqToHom h' := by
      rintro A B _ _ m _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, by simp⟩
    exact key _ _ _ (exists_systemIso_eq _ _ (fun _ => rfl) _ _ hQ.2)
      (exists_systemIso_eq _ _ (fun _ => rfl) _ _ hQ.2)

end FurtherTheory.GraphHQFT
