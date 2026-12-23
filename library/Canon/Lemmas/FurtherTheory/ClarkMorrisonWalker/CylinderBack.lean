/-
Cylinders back along cylinders.
-/
import Canon.Lemmas.ClarkMorrisonWalker.UpsideDown
import Canon.Lemmas.Export.LinkHom.BaseChange
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SphericalColours
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Unmarking

/-!
# Cylinders back along cylinders

Cylinders between smoothings with potentials are isomorphisms.  The inverse is a multiple of
cylinders too, which lead back along the same circles: between circles without marks these are the
cylinders turned upside down.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders.exists_back`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DisCob

section Circles

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] {Y : DisorientedSurface S T}

/-- Cylinders between circles without marks, turned upside down, are cylinders back along them. -/
theorem DisorientedSurface.IsCylinders.upsideDown (h : Y.IsCylinders) :
    Y.upsideDown.IsCylinders ∧ (∀ c, Y.upsideDown.upperComp c = Y.lowerComp c) ∧
      ∀ e, Y.upsideDown.lowerComp e = Y.upperComp e := by
  have h₁ : ∀ c, Y.upsideDown.upperComp c = Y.lowerComp c := by
    rintro ⟨c | m⟩
    exacts [rfl, isEmptyElim m]
  have h₂ : ∀ e, Y.upsideDown.lowerComp e = Y.upperComp e := by
    rintro ⟨c | m⟩
    exacts [rfl, isEmptyElim m]
  refine ⟨{ lower := fun k => ?_, upper := fun k => ?_, dots := h.dots, euler := ?_ }, h₁, h₂⟩
  · exact (h.upper k).imp fun e he => (h₂ e).trans he
  · exact (h.lower k).imp fun c hc => (h₁ c).trans hc
  · have : IsEmpty (EndMark T S) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
    have : IsEmpty (EndMark S T) := ⟨Sum.elim isEmptyElim isEmptyElim⟩
    have := h.euler
    rw [eulerChar, Nat.card_of_isEmpty] at this ⊢
    exact this

/-- Over the Gaussian integers at `ω = i` cylinders between circles without marks are undone, up to
a power of `i`, by those turned upside down. -/
theorem DisorientedSurface.IsCylinders.exists_comp_upsideDown (h : Y.IsCylinders) :
    ∃ k : ℕ, (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫
      ofSurface Y.upsideDown = (gaussianI : GaussianInt) ^ k • 𝟙 _ := by
  obtain ⟨h', e₁, e₂⟩ := h.upsideDown
  obtain ⟨col⟩ := h.isSpherical.nonempty_colouring_circles
  let a : S.Circle ⊕ S.Mark × Bool → Bool :=
    Sum.elim (fun c => col.1 (Y.regionOf (inl c))) fun x => isEmptyElim x.1
  let b : T.Circle ⊕ T.Mark × Bool → Bool :=
    Sum.elim (fun c => col.1 (Y.regionOf (inr (inl c)))) fun x => isEmptyElim x.1
  have hY : Y.IsColouredBy a b :=
    ⟨col, ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl, fun m => isEmptyElim m⟩
  have hY' : Y.upsideDown.IsColouredBy b a :=
    ⟨⟨col.1, col.2⟩, ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl, fun m => isEmptyElim m⟩
  have hP : (product S).IsColouredBy a a :=
    ⟨⟨Sum.elim (fun c => a (inl c)) fun x => isEmptyElim x.1, fun z : S.Mark => isEmptyElim z⟩,
      ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun _ => rfl, fun m => isEmptyElim m⟩
  have hS := isCylinders_product_circles S
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), ← ofSurface_product]
  refine exists_pow_smul_of_isSpherical_circles (h.comp h').isSpherical hS.isSpherical
    (fun c c' => (h.endComp_comp_eq_iff _ h.euler c c').trans ?_) (hY.comp hY') hP
  have e₃ : ∀ c, Y.upsideDown.endComp (Sum.map (h.cycleEquiv h.euler) id c) =
      Y.lowerComp (Sum.elim id id c) := by
    rintro (c | c)
    · exact (e₂ _).trans (h.upperComp_cycleEquiv h.euler c)
    · exact e₁ c
  have e₄ : ∀ c, (product S).endComp c = (product S).lowerComp (Sum.elim id id c) := by
    rintro (c | ⟨c | m⟩)
    exacts [rfl, rfl]
  exact ⟨fun e => (e₄ c).trans ((congrArg _ ((h.bijective h.euler).1.1 ((e₃ c).symm.trans
      (e.trans (e₃ c'))))).trans (e₄ c').symm),
    fun e => (e₃ c).trans ((congrArg _ ((hS.bijective hS.euler).1.1 ((e₄ c).symm.trans
      (e.trans (e₄ c'))))).trans (e₃ c').symm)⟩

end Circles

/-- The surface leads back along the cylinders: a circle of the target leads to the one from which
they come, and the surface takes the same colours at its ends. -/
structure DisorientedSurface.IsBackAlong {S T : DisorientedSmoothing} (Y' : DisorientedSurface T S)
    (Y : DisorientedSurface S T) : Prop where
  comp_eq_iff (c e) : Y'.upperComp c = Y'.lowerComp e ↔ Y.lowerComp c = Y.upperComp e
  isColouredBy {a b} : Y.IsColouredBy a b → Y'.IsColouredBy b a

/-- Surfaces that differ by a power of `i` over the Gaussian integers do so, with `ω` for `i`, over
every ring with `ω ^ 2 = -1`. -/
theorem DisCob.ofSurface_eq_pow_smul {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    {S T : DisorientedSmoothing} {Y Y' : DisorientedSurface S T} {k : ℕ}
    (h : (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) =
      (gaussianI : GaussianInt) ^ k • ofSurface Y') :
    (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = (ω : R) ^ k • ofSurface Y' := by
  obtain ⟨g, hg⟩ := Export.exists_ringHom_gaussianI ω hω
  have := congrArg (Export.disCobBaseChange hg).map h
  rwa [Export.disCobBaseChange_ofSurface, Export.disCobBaseChange_smul,
    Export.disCobBaseChange_ofSurface, map_pow, hg] at this

open PairCancel in
/-- **Cylinders between smoothings with potentials are undone by cylinders back along them**, up to
a power of `ω`, where `ω ^ 2 = -1`. -/
theorem DisorientedSurface.IsCylinders.exists_back {R : Type} [CommRing R] {ω : Rˣ}
    (hω : (ω : R) ^ 2 = -1) {S T : DisorientedSmoothing} (hS : HasPotential S)
    (hT : HasPotential T) {Y : DisorientedSurface S T} (h : Y.IsCylinders) :
    ∃ Y' : DisorientedSurface T S, Y'.IsCylinders ∧ Y'.IsBackAlong Y ∧
      ∃ k : ℕ, (ofSurface Y : (of S : DisCob R ω) ⟶ of T) ≫ ofSurface Y' = (ω : R) ^ k • 𝟙 _ := by
  have glue : ∀ {S T U : DisorientedSmoothing} (f : DisorientedSurface S T)
      (g : DisorientedSurface T U), (ofSurface f : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫
        ofSurface g = ofSurface (f.comp g) := fun f g =>
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)
  obtain ⟨Y', h₁, h₂, k, hk⟩ : ∃ Y' : DisorientedSurface T S, Y'.IsCylinders ∧ Y'.IsBackAlong Y ∧
      ∃ k : ℕ, (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫ ofSurface Y' =
        (gaussianI : GaussianInt) ^ k • 𝟙 _ := by
    refine induction_marks (P := fun {S T} Y => Y.IsCylinders → ∃ Y' : DisorientedSurface T S,
      Y'.IsCylinders ∧ Y'.IsBackAlong Y ∧ ∃ k : ℕ,
        (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≫ ofSurface Y' =
          (gaussianI : GaussianInt) ^ k • 𝟙 _)
      (fun Y h => ?_) (fun Y x hx ih h => ?_) (fun Y x hx ih h => ?_) hS hT Y h
    · obtain ⟨h', e₁, e₂⟩ := h.upsideDown
      exact ⟨Y.upsideDown, h', ⟨fun c e => by rw [e₁, e₂]; rfl, fun ⟨col, ⟨ha, _⟩, hb, _⟩ =>
        ⟨⟨col.1, col.2⟩, ⟨hb, isEmptyElim⟩, ha, isEmptyElim⟩⟩, h.exists_comp_upsideDown⟩
    · have hf : (cap x hx).IsCylinders := ⟨connects_cap x hx, fun _ => rfl, eulerChar_cap x hx⟩
      obtain ⟨Z, hZ, hb, k, hk⟩ := ih (h.comp hf)
      refine ⟨(cap x hx).comp Z, hf.comp hZ, ⟨fun c e => ?_, fun hc => ?_⟩, k, ?_⟩
      · refine (hf.endComp_comp_eq_iff Z hf.euler (inr c) (inl e)).trans ((hb.comp_eq_iff _ _).trans
          ((hf.endComp_comp_eq_iff_above Y hf.euler (inl c) (inr _)).trans ?_))
        show Y.lowerComp c = Y.upperComp ((hf.cycleEquiv _).symm (hf.cycleEquiv _ e)) ↔ _
        rw [Equiv.symm_apply_apply]
      · obtain ⟨_, h'⟩ := exists_isColouredBy_cap x hx (isColouring_upper hc)
        exact h'.comp (hb.isColouredBy (hc.comp h'))
      · rw [← hk, ← glue, ← glue, Category.assoc]
    · have hf : (cup x hx).IsCylinders := ⟨connects_cup x hx, fun _ => rfl, eulerChar_cup x hx⟩
      obtain ⟨Z, hZ, hb, k, hk⟩ := ih (hf.comp h)
      refine ⟨Z.comp (cup x hx), hZ.comp hf, ⟨fun c e => ?_, fun hc => ?_⟩, k,
        (cancel_epi (cancelIso x hx (ω := gaussianI)).inv).1 ?_⟩
      · refine (hf.endComp_comp_eq_iff_above Z hf.euler (inr c) (inl e)).trans
          ((hb.comp_eq_iff _ _).trans
          ((hf.endComp_comp_eq_iff Y hf.euler (inl _) (inr e)).trans ?_))
        show Y.lowerComp (hf.cycleEquiv _ ((hf.cycleEquiv _).symm c)) = Y.upperComp e ↔ _
        rw [Equiv.apply_symm_apply]
      · obtain ⟨_, h'⟩ := exists_isColouredBy_cup x hx (isColouring_lower hc)
        exact (hb.isColouredBy (h'.comp hc)).comp h'
      · rw [← glue, Category.assoc] at hk
        show (_ • ofSurface (cup x hx)) ≫ _ = (_ • ofSurface (cup x hx)) ≫ _
        rw [← glue, Linear.smul_comp, reassoc_of% hk, Linear.smul_comp, Category.id_comp,
          Linear.comp_smul, Category.comp_id, smul_comm]
  rw [glue, ← ofSurface_product] at hk
  refine ⟨Y', h₁, h₂, k, ?_⟩
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), ← ofSurface_product]
  exact ofSurface_eq_pow_smul hω hk

end ClarkMorrisonWalker
