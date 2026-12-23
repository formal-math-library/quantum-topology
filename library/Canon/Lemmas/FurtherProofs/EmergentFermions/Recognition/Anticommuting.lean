import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Generators
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.LoopProducts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents

/-!
# Transformations at two anticommuting fermions

The exchange of two isomorphic endomorphisms of an object is that of fermions when it is the
negative of the exchange along an isomorphism. If two pseudofunctors carry the products of pairs of
lines to invertible endomorphisms with such exchanges, any equivalence of the values at the object
that carries one of the generators to the other extends to a transformation on the endomorphisms of
the object.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Anticommutes`: the exchange of fermions.
* `FurtherProofs.EmergentFermions.exists_pointTrans_of_loops`: transformations on endomorphisms.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

section Anticommutes

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)] {X : D}

/-- An exchange of isomorphic endomorphisms is the negative of the one along an isomorphism. -/
def Anticommutes {f g : X ⟶ X} (e : f ≫ g ≅ g ≫ f) : Prop :=
  ∃ w : f ≅ g, e.hom = -(w.hom ▷ g ≫ g ◁ w.inv)

/-- Isomorphic endomorphisms anticommute. -/
theorem Anticommutes.of_iso {f g f' g' : X ⟶ X} {e : f ≫ g ≅ g ≫ f} {e' : f' ≫ g' ≅ g' ≫ f'}
    (h : Anticommutes e') (a : f ≅ f') (b : g ≅ g')
    (he : e.hom ≫ b.hom ▷ f ≫ g' ◁ a.hom = a.hom ▷ g ≫ f' ◁ b.hom ≫ e'.hom) : Anticommutes e := by
  obtain ⟨w, hw⟩ := h
  refine ⟨a ≪≫ w ≪≫ b.symm, ?_⟩
  rw [← cancel_mono (b.hom ▷ f ≫ g' ◁ a.hom), he, hw]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, whisker_exchange_assoc b.hom, whisker_exchange_assoc b.hom]
  simp [whisker_exchange_assoc]

/-- The image of an exchange of fermions. -/
theorem Anticommutes.map (k : Type*) [Field k] [∀ a b : D, Linear k (a ⟶ b)] {E : Type u₁}
    [Bicategory.{w₁, v₁} E] [∀ a b : E, Preadditive (a ⟶ b)] [∀ a b : E, Linear k (a ⟶ b)]
    (P : D ⥤ᵖ E) [P.LocallyLinear k] {f g : X ⟶ X} {e : f ≫ g ≅ g ≫ f} (h : Anticommutes e) :
    Anticommutes (P.mapSquare e) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨P.map₂Iso w, ?_⟩
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [hw, ← neg_one_smul k, Pseudofunctor.LocallyLinear.map₂_smul]
  simp

/-- An exchange of fermions read along isomorphisms in the source of a pseudofunctor. -/
theorem Anticommutes.mapSquare_of_iso {C : Type u₁} [Bicategory.{w₁, v₁} C] {G : C ⥤ᵖ D} {x : C}
    {f g f' g' : x ⟶ x} {e : f ≫ g ≅ g ≫ f} {e' : f' ≫ g' ≅ g' ≫ f'}
    (h : Anticommutes (G.mapSquare e')) (a : f ≅ f') (b : g ≅ g')
    (he : e.hom ≫ b.hom ▷ f ≫ g' ◁ a.hom = a.hom ▷ g ≫ f' ◁ b.hom ≫ e'.hom) :
    Anticommutes (G.mapSquare e) := by
  refine h.of_iso (G.map₂Iso a) (G.map₂Iso b) ?_
  have h' := congrArg (fun t => (G.mapComp f g).inv ≫ G.map₂ t ≫ (G.mapComp g' f').hom) he
  simpa [Pseudofunctor.mapSquare] using h'

/-- A square at one of two fermions gives one at the other that respects their exchange. -/
theorem exists_square_of_anticommutes (k : Type*) [Field k] [∀ a b : D, Linear k (a ⟶ b)]
    [LocallyLinear k D] {Y : D} {u : X ⟶ Y} {f g : X ⟶ X} {f' g' : Y ⟶ Y}
    {e : f ≫ g ≅ g ≫ f} {e' : f' ≫ g' ≅ g' ≫ f'} (h : Anticommutes e) (h' : Anticommutes e')
    (n : f ≫ u ≅ u ≫ f') :
    ∃ n' : g ≫ u ≅ u ≫ g', LegsComm (sqVPaste n n') (sqVPaste n' n) e.hom e'.hom := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  let m : g ≫ u ≅ u ≫ g' := whiskerRightIso w.symm u ≪≫ n ≪≫ whiskerLeftIso u w'
  have h : LegsComm n m w.hom w'.hom := by simp [LegsComm, m]
  have h₂ := h.sqVPaste (h.inv w w')
  refine ⟨m, ?_⟩
  rw [hw, hw']
  unfold LegsComm at h₂ ⊢
  rw [← neg_one_smul k (w.hom ▷ _ ≫ _), ← neg_one_smul k (w'.hom ▷ _ ≫ _),
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, h₂]

end Anticommutes

/-- An equivalence to an object with simple identity is simple. -/
theorem simple_of_isEquivalence {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
    {x y : D} [Simple (𝟙 y)] {f : x ⟶ y} (hf : IsEquivalence f) : Simple f :=
  have := Reduction.isEquivalence_precomp (z := y) hf
  @Simple.of_iso _ _ _ _ _ (simple_obj (precomp y f) (𝟙 y)) (ρ_ f).symm

section PointTrans

variable {k : Type w} [Field k] [IsAlgClosed k] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u}
  [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D] (hD : IsFiniteSemisimpleTwoCategory D k) {F F' : M ⥤ᵖ D} {R : M}

omit [IsAlgClosed k] in
/-- Squares at generating lines that respect products extend to a transformation on the
endomorphisms of the object. -/
theorem exists_pointTrans_of_squares {V : Type*} [AddMonoid V] (S : LoopProducts V R)
    (hgen : ∀ c, IsGenerated S.loop (F.mapFunctor R R) (F'.mapFunctor R R) c)
    (hdiag : ∀ a (θ : S.loop a ⟶ S.loop a), ∃ r : k, F.map₂ θ = r • 𝟙 _ ∧ F'.map₂ θ = r • 𝟙 _)
    (hoff : ∀ a b, a ≠ b → ∀ θ : S.loop a ⟶ S.loop b, F.map₂ θ = 0 ∧ F'.map₂ θ = 0)
    {u : F.obj R ⟶ F'.obj R} (n : ∀ a, (S.map F).loop a ≫ u ≅ u ≫ (S.map F').loop a)
    (hn : ∀ {a b c} (h : a + b = c),
      LegsComm (sqVPaste (n a) (n b)) (n c) ((S.map F).mul h).hom ((S.map F').mul h).hom) :
    ∃ t : PointTrans R F F', t.app = u := by
  refine exists_pointTrans_of_generators k hgen n (fun {a b} θ => ?_) fun a b =>
    ⟨a + b, S.mul rfl, hn rfl⟩
  unfold LegsComm
  by_cases h : a = b
  · subst h
    obtain ⟨r, h, h'⟩ := hdiag a θ
    rw [h, h', LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
    simp
  · obtain ⟨h, h'⟩ := hoff a b h θ
    rw [h, h', LocallyLinear.zero_whiskerRight k, LocallyLinear.whiskerLeft_zero k,
      Limits.zero_comp, Limits.comp_zero]

variable (S : LoopProducts (ZMod 2 × ZMod 2) R)

include hD in
/-- **An equivalence of the values of two pseudofunctors at an object with anticommuting lines
extends to a transformation on the endomorphisms of the object.** -/
theorem exists_pointTrans_of_loops
    (hgen : ∀ c, IsGenerated S.loop (F.mapFunctor R R) (F'.mapFunctor R R) c)
    (hdiag : ∀ a (θ : S.loop a ⟶ S.loop a), ∃ r : k, F.map₂ θ = r • 𝟙 _ ∧ F'.map₂ θ = r • 𝟙 _)
    (hoff : ∀ a b, a ≠ b → ∀ θ : S.loop a ⟶ S.loop b, F.map₂ θ = 0 ∧ F'.map₂ θ = 0)
    (i : S.loop 0 ≅ 𝟙 R)
    (hF : Anticommutes (F.mapSquare (S.exchange (a := (1, 0)) (b := (0, 1)) (c := (1, 1)) rfl rfl)))
    (hF' : Anticommutes
      (F'.mapSquare (S.exchange (a := (1, 0)) (b := (0, 1)) (c := (1, 1)) rfl rfl)))
    [Simple (𝟙 (F'.obj R))] {u : F.obj R ⟶ F'.obj R} (hu : IsEquivalence u)
    (hn : Nonempty (F.map (S.loop (1, 0)) ≫ u ≅ u ≫ F'.map (S.loop (1, 0)))) :
    ∃ t : PointTrans R F F', t.app = u := by
  obtain ⟨n₁⟩ := hn
  obtain ⟨n₂, h₂⟩ := exists_square_of_anticommutes k hF hF' n₁
  have hsimple (a) : Simple (F.map (S.loop a) ≫ u) := by
    let e : F.map (S.loop a) ≫ F.map (S.loop a) ≅ 𝟙 _ := (F.mapComp _ _).symm ≪≫
      F.map₂Iso (S.mul (CharTwo.add_self_eq_zero a) ≪≫ i) ≪≫ F.mapId R
    have := Reduction.isEquivalence_precomp (z := F'.obj R)
      (⟨_, ⟨e.symm⟩, ⟨e⟩⟩ : IsEquivalence (F.map (S.loop a)))
    have := simple_of_isEquivalence hu
    exact simple_obj (precomp (F'.obj R) (F.map (S.loop a))) u
  have hex (a) : ∃ m : F.map (S.loop a) ≫ u ≅ u ≫ F'.map (S.loop a),
      (∀ h : a = (1, 0), m = h ▸ n₁) ∧ ∀ h : a = (0, 1), m = h ▸ n₂ := by
    obtain ⟨a, b⟩ := a
    obtain rfl | rfl := bit_cases a <;> obtain rfl | rfl := bit_cases b
    · exact ⟨whiskerRightIso (F.map₂Iso i ≪≫ F.mapId R) u ≪≫ λ_ u ≪≫ (ρ_ u).symm ≪≫
        whiskerLeftIso u (F'.map₂Iso i ≪≫ F'.mapId R).symm, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · exact ⟨n₂, fun h => absurd h (by decide), fun _ => rfl⟩
    · exact ⟨n₁, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact ⟨whiskerRightIso ((S.map F).mul (a := (1, 0)) (b := (0, 1)) rfl).symm u ≪≫
        sqVPaste n₁ n₂ ≪≫ whiskerLeftIso u ((S.map F').mul (a := (1, 0)) (b := (0, 1)) rfl),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  choose n hn₁ hn₂ using hex
  obtain ⟨n', hn'⟩ := LoopProducts.exists_squares (k := k) (S.map F) (S.map F') n
    (fun a => id_nonzero (F.map (S.loop a) ≫ u))
    (fun a => LineFamily.exists_eq_smul_id hD (F.map (S.loop a) ≫ u)) (by
      rw [S.map_exchange, S.map_exchange, hn₁ _ rfl, hn₂ _ rfl]
      exact h₂)
  exact exists_pointTrans_of_squares S hgen hdiag hoff n' hn'

end PointTrans

end FurtherProofs.EmergentFermions
