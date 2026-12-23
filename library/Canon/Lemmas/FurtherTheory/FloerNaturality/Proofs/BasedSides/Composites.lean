/-
Composites of steps off a frame between the sides in it.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherTheory.FloerNaturality.BasedIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Germs
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Transport
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor

/-!
# Composites of steps off a frame

The sides in a frame through the basepoint are sides of the based manifold, and between any two of
them there is a composite of steps off the frame.

## Main definitions and results

* `FurtherTheory.FloerNaturality.BasedSide.image`: the image of a side;
* `FurtherTheory.FloerNaturality.IsFrame.exists_isCompositeOff`: the composites.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold}

/-! ### Sides -/

/-- The image of a side under a based diffeomorphism. -/
def BasedSide.image (U : BasedSide X) (d : BasedDiffeomorphism X X) : BasedSide X where
  carrier := d.toDiffeomorph '' U.carrier
  exists_isSplittingSet := by
    obtain ⟨f, hf, Z, k, hs, hU⟩ := U.exists_isSplittingSet
    refine ⟨_, isMorseFunction_comp_symm d.toDiffeomorph hf, _, _,
      isSplitting_pushField d.toDiffeomorph hf.1 hs, ?_⟩
    rw [← hU]
    exact (d.toDiffeomorph.toHomeomorph.image_eq_preimage_symm {x | k x < 0}).symm
  mem_frontier := by
    rw [show d.toDiffeomorph '' U.carrier = d.toDiffeomorph.toHomeomorph '' U.carrier from rfl,
      ← d.toDiffeomorph.toHomeomorph.image_frontier]
    exact ⟨X.basepoint, U.mem_frontier, d.map_basepoint⟩

/-- The common point of a frame is on the boundary of every side in it. -/
theorem IsFrameSide.mem_frontier {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f g : M → ℝ} {Z : M → E3} {S A B U : Set M}
    {w : M} (hU : IsFrameSide A B w f U) (h : IsFrame g Z S A B w) (hf : IsMorseFunction (𝓡 3) f)
    (hfg : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) : w ∈ frontier U := by
  obtain ⟨Y, k, hs, -, rfl, -, -, hk⟩ := hU.exists_isSplitting h hf hfg
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  have hkw : k w = 0 := hk.eq_of_nhds.trans (sub_self _)
  refine ⟨mem_closure_of_cut hs.cut hφ hkw.le, fun hi => ?_⟩
  have h0 : w ∈ {x | k x < 0} := interior_subset hi
  exact (show k w < 0 from h0).ne hkw

/-- A side in a frame through the basepoint is a side of the based manifold. -/
theorem IsSideOfGerm.exists_basedSide {g : X.carrier → ℝ} {Z : X.carrier → E3}
    {T A B U : Set X.carrier} (hU : IsSideOfGerm g A B X.basepoint U)
    (h : IsFrame g Z T A B X.basepoint) : ∃ V : BasedSide X, V.carrier = U := by
  obtain ⟨f, hf, hfg, hU⟩ := hU
  exact ⟨⟨U, ⟨f, hf, hU.isSplittingSet⟩, hU.mem_frontier h hf hfg⟩, rfl⟩

/-- A diffeomorphism which is the identity near a frame keeps the sides in it. -/
theorem IsSideOfGerm.image {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {g : M → ℝ} {A B U : Set M} {w : M} (h : IsSideOfGerm g A B w U)
    (hw : w ∈ A ∪ B) (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (he : ∀ x ∈ A ∪ B, ∀ᶠ y in 𝓝 x, e y = y) :
    IsSideOfGerm g A B w (e '' U) := by
  obtain ⟨f, hf, hfg, ⟨Z, k, hs, rfl⟩, hA, hB, hfw⟩ := h
  have hfix : ∀ x ∈ A ∪ B, e x = x := fun x hx => (he x hx).self_of_nhds
  have hcl : e '' closure {x | k x < 0} = closure (e '' {x | k x < 0}) :=
    e.toHomeomorph.image_closure _
  have hsym : ∀ᶠ y in 𝓝 w, e.symm y = y := (he w hw).mono fun y hy =>
    (congrArg e.symm hy).symm.trans (e.symm_apply_apply y)
  refine ⟨f ∘ e.symm, isMorseFunction_comp_symm e hf, fun x hx =>
    (eventuallyEq_of_eventually_eq (he x hx) f Z).1.trans (hfg x hx),
    ⟨_, _, isSplitting_pushField e hf.1 hs,
      (e.toHomeomorph.image_eq_preimage_symm {x | k x < 0}).symm⟩,
    fun x hx hxw => ⟨x, hA x hx hxw, hfix x (.inl hx)⟩, fun x hx hxw hc => ?_, ?_⟩
  · rw [← hcl] at hc
    obtain ⟨y, hy, hyx⟩ := hc
    obtain rfl : y = x := e.injective (hyx.trans (hfix x (.inr hx)).symm)
    exact hB y hx hxw hy
  · have hew : e.symm w = w := hsym.self_of_nhds
    filter_upwards [hfw, hsym] with x h1 h2
    rw [Function.comp_apply, Function.comp_apply, h2, hew, ← h1]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
      obtain rfl : y = x := by rw [← h2, ← hyx, e.symm_apply_apply]
      exact hy, fun hx => ⟨x, hx, (congrArg e h2).symm.trans (e.apply_symm_apply x)⟩⟩

/-- A side in a frame is above every part of its lower half. -/
theorem IsSideOfGerm.isAbove {g f : X.carrier → ℝ} {A A' B : Set X.carrier} {U : BasedSide X}
    (h : IsSideOfGerm g A B X.basepoint U.carrier) (hA : A' ⊆ A) (hg : ∀ x ∈ A', g =ᶠ[𝓝 x] f) :
    U.IsAbove f A' := by
  obtain ⟨f', hf', hfg, h1, h2, -, -⟩ := h
  exact ⟨f', hf', fun x hx => (hfg x (.inl (hA hx))).trans (hg x hx), h1, fun x hx => h2 x (hA hx)⟩

/-- A side in a frame is below every part of its upper half. -/
theorem IsSideOfGerm.isBelow {g f : X.carrier → ℝ} {A B B' : Set X.carrier} {U : BasedSide X}
    (h : IsSideOfGerm g A B X.basepoint U.carrier) (hB : B' ⊆ B) (hg : ∀ x ∈ B', g =ᶠ[𝓝 x] f) :
    U.IsBelow f B' := by
  obtain ⟨f', hf', hfg, h1, -, h3, -⟩ := h
  exact ⟨f', hf', fun x hx => (hfg x (.inr (hB hx))).trans (hg x hx), h1, fun x hx => h3 x (hB hx)⟩

/-! ### Composites -/

variable {C : Type u} [Category.{v} C] {S : SideFunctor X C} {K : Set X.carrier}
  {P : BasedSide X → Prop}

/-- Moves off a set which holds the basepoint have composites. -/
theorem exists_isCompositeOff_of_isFlowMovableOff (hK : X.basepoint ∈ K)
    (hP : ∀ U, P U → ∀ d : BasedDiffeomorphism X X, (∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) → P (U.image d))
    {U V : BasedSide X} (hU : P U) (h : IsFlowMovableOff 3 K U.carrier V.carrier) :
    ∃ φ : S.obj U ≅ S.obj V, S.IsCompositeOff P K φ := by
  have key : ∀ B, IsFlowMovableOff 3 K U.carrier B → ∃ V : BasedSide X, V.carrier = B ∧ P V ∧
      ∃ φ : S.obj U ≅ S.obj V, S.IsCompositeOff P K φ := fun B hB => by
    induction hB with
    | refl => exact ⟨U, rfl, hU, Iso.refl _, .refl U hU⟩
    | @tail A B _ hAB ih =>
      obtain ⟨V, rfl, hV, φ, hφ⟩ := ih
      obtain ⟨ψ, Y, hY, hψ, hYK, rfl⟩ := hAB
      have hfix : ∀ t, ∀ x, Y x = 0 → ψ t x = x := fun t x hx =>
        hψ.eq_self_of_field_eq_zero hY hx t
      have hiso : IsIsotopyOn univ {X.basepoint} hψ.timeDiffeo :=
        ⟨hψ.contMDiff, hψ.map_zero, fun _ x hx => (hx (mem_univ x)).elim, fun t x hx => by
          obtain rfl : x = X.basepoint := hx
          exact hfix t _ (hYK _ hK).self_of_nhds⟩
      have hd : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, hiso.based 1 y = y := fun x hx =>
        (hYK x hx).mono fun y hy => hfix 1 y hy
      exact ⟨V.image (hiso.based 1), rfl, hP V hV _ hd, _, hφ.trans (.carry (hiso.based 1)
        (hiso.isIsotopicToId 1) hV (hP V hV _ hd) rfl hd)⟩
  obtain ⟨V', hV, -, φ, hφ⟩ := key _ h
  obtain rfl := BasedSide.ext hV
  exact ⟨φ, hφ⟩

/-- Bends off a set which holds the basepoint have composites. -/
theorem exists_isCompositeOff_of_isBendOff (hK : X.basepoint ∈ K) {U V : BasedSide X} (hU : P U)
    (hV : P V) (h : IsBendOff K U.carrier V.carrier) :
    ∃ φ : S.obj U ≅ S.obj V, S.IsCompositeOff P K φ := by
  obtain ⟨ψ, hψ, hd⟩ := isBendOff_iff.1 h
  have hw : X.basepoint ∉ ψ.source := disjoint_right.1 hd hK
  obtain ⟨φ, hφ⟩ := S.exists_isBend hψ hw
  exact ⟨φ, .bend hU hV hψ hw hd hφ⟩

variable (S) in
/-- **Any two sides in a frame through the basepoint have a composite of steps off it**, through
sides in the frame. -/
theorem IsFrame.exists_isCompositeOff {g : X.carrier → ℝ} {Z : X.carrier → E3}
    {T A B : Set X.carrier} (h : IsFrame g Z T A B X.basepoint) {U V : BasedSide X}
    (hU : IsSideOfGerm g A B X.basepoint U.carrier)
    (hV : IsSideOfGerm g A B X.basepoint V.carrier) :
    ∃ φ : S.obj U ≅ S.obj V,
      S.IsCompositeOff (fun W => IsSideOfGerm g A B X.basepoint W.carrier) (A ∪ B) φ := by
  have hw : X.basepoint ∈ A ∪ B := .inl h.mem_low.1
  let N : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  have hE : Relation.EqvGen (IsFrameStep g A B X.basepoint) U.carrier V.carrier :=
    IsFrame.eqvGen_isFrameStep (M := N) h hU hV
  have hside : ∀ {P Q : Set X.carrier}, Relation.EqvGen (IsFrameStep g A B X.basepoint) P Q →
      (IsSideOfGerm g A B X.basepoint P ↔ IsSideOfGerm g A B X.basepoint Q) := fun {P Q} h => by
    induction h with
    | rel P Q h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
    | refl P => exact Iff.rfl
    | symm P Q _ ih => exact ih.symm
    | trans P Q R _ _ ih ih' => exact ih.trans ih'
  have key : ∀ {P Q : Set X.carrier}, Relation.EqvGen (IsFrameStep g A B X.basepoint) P Q →
      IsSideOfGerm g A B X.basepoint P → ∀ U V : BasedSide X, U.carrier = P → V.carrier = Q →
        ∃ φ : S.obj U ≅ S.obj V,
          S.IsCompositeOff (fun W => IsSideOfGerm g A B X.basepoint W.carrier) (A ∪ B) φ :=
      fun {P Q} hPQ => by
    induction hPQ with
    | rel P Q h =>
      rintro - U V rfl rfl
      exact h.2.2.elim (exists_isCompositeOff_of_isFlowMovableOff hw
        (fun W hW d hd => hW.image hw d.toDiffeomorph hd) h.1)
        (exists_isCompositeOff_of_isBendOff hw h.1 h.2.1)
    | refl P =>
      rintro hP U V rfl hV
      obtain rfl := BasedSide.ext hV
      exact ⟨Iso.refl _, .refl _ hP⟩
    | symm P Q hPQ ih =>
      intro hQ U V hU hV
      obtain ⟨φ, hφ⟩ := ih ((hside hPQ).2 hQ) V U hV hU
      exact ⟨φ.symm, hφ.symm⟩
    | trans P Q R hPQ _ ih ih' =>
      intro hP U V hU hV
      have hQ := (hside hPQ).1 hP
      obtain ⟨W, hW⟩ := hQ.exists_basedSide h
      obtain ⟨φ, hφ⟩ := ih hP U W hU hW
      obtain ⟨φ', hφ'⟩ := ih' hQ W V hW hV
      exact ⟨φ ≪≫ φ', hφ.trans hφ'⟩
  exact key hE hU U V rfl rfl

end FurtherTheory.FloerNaturality

end
