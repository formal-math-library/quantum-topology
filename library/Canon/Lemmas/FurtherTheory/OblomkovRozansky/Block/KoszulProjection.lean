/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.SliceValue
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ThreeRoots

/-!
# The Knörrer functors on the slice are push-forwards

With values on `𝒳_2°` the Knörrer functor is the pullback to the points with `X` upper triangular,
followed by the push-forward.  The same is true for products of Knörrer functors for three blocks of
strands.

## Main results

* `FurtherNotions.KnorrerPush.IsKoszulFamily.inflate`: functors with values of Koszul form for a block.
* `FurtherTheory.nonempty_sliceKnorrer_iso`: the Knörrer functor.
* `FurtherTheory.nonempty_fullProduct_iso`: the products for three blocks.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.GSlice (SlicePoint sliceSpace slicePotential slicePotential_toSlice
  toSlice_ofSlice)
open OblomkovRozansky

namespace FurtherNotions.KnorrerPush

variable {n s m : ℕ} (h : s + m ≤ n) {S₀ T₀ Z₀ : BorelSpace Unit unitFunctions m 2}
  {S T Z : BorelSpace Unit unitFunctions n 2} {i₀ : Morphism Z₀ S₀} {p₀ : Morphism Z₀ T₀}
  {i : Morphism Z S} {p : Morphism Z T} (f : Morphism S (inflateSpace h S₀))
  (g : Morphism T (inflateSpace h T₀)) {u : Z.Point → Z₀.Point}
  (hf : ∀ z, f.toFun (i.toFun z) = i₀.toFun (u z)) (hg : ∀ z, g.toFun (p.toFun z) = p₀.toFun (u z))

include hf hg

/-- Fields for a block of strands that correspond on `Z₀` do so on `Z`. -/
theorem map_comap_inflateForm {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {q : W →ₗ[ℂ] V}
    {q' : W' →ₗ[ℂ] V'} {d : S₀.Field W W'} {d' : T₀.Field V V'}
    (hd : ∀ U z v, q' (d U (i₀.toFun z) v) = d' U (p₀.toFun z) (q v)) (U z v) :
    q' (f.comap (inflateForm h d) U (i.toFun z) v) =
      g.comap (inflateForm h d') U (p.toFun z) (q v) := by
  rw [comap_apply, comap_apply, hf, hg]
  by_cases hU : ∃ U' : Finset (Root m 2), U = U'.map (blockRoot h)
  · obtain ⟨U, rfl⟩ := hU
    rw [inflateForm, inflateForm, Forms.comap_apply_map, Forms.comap_apply_map]
    exact hd U _ v
  · push Not at hU
    rw [inflateForm, inflateForm, Forms.comap_apply_of_forall_ne _ _ hU,
      Forms.comap_apply_of_forall_ne _ _ hU]
    exact map_zero q'

variable {F : S₀.Point → ℂ} {F' : T₀.Point → ℂ} {ι : Type} [Fintype ι] {c : ι → S₀.Point → ℂ}
  {χ : ι → StrongGroup Unit m 2 → ℂˣ}

/-- A factorization of Koszul form for a block of strands, on a space for all strands. -/
theorem HasKoszulPart.inflate {X : MixedFactorization S₀ F} {E : MixedFactorization T₀ F'}
    {q : X.carrier →ₗ[ℂ] E.carrier} (k : HasKoszulPart i₀ p₀ X E c χ q) :
    HasKoszulPart i p (f.pullbackObj (inflateObj h X)) (g.pullbackObj (inflateObj h E))
      (fun a z => c a (f.toFun z)) (fun a s => χ a (blockStrong Unit 2 h s)) q where
  exists_isKoszulPart := by
    obtain ⟨_, _, _, k⟩ := k.exists_isKoszulPart
    have e : (g.pullbackObj (inflateObj h E)).rep = E.rep.comp (blockHom Unit 2 h) :=
      pullbackObj_rep _
    exact ⟨_, _, _, e ▸ isKoszulPart_pullback_inflate h f k⟩
  map_rep s v := by
    rw [pullbackObj_rep, pullbackObj_rep]
    exact k.map_rep _ v
  map_sign := k.map_sign
  map_diff := map_comap_inflateForm h f g hf hg k.map_diff

/-- A functor with values of Koszul form for a block of strands, on a space for all strands. -/
theorem IsKoszulFamily.inflate {C : Type*} [Category* C]
    {A : C ⥤ LargeHomotopyCategory (split := false) S₀ F}
    {E : C ⥤ LargeHomotopyCategory (split := false) T₀ F'}
    {q : ∀ X, (A.obj X).as.carrier →ₗ[ℂ] (E.obj X).as.carrier}
    (k : IsKoszulFamily i₀ p₀ A E c χ q) :
    IsKoszulFamily i p (A ⋙ inflateHomotopy h ⋙ f.pullbackHomotopy)
      (E ⋙ inflateHomotopy h ⋙ g.pullbackHomotopy) (fun a z => c a (f.toFun z))
        (fun a s => χ a (blockStrong Unit 2 h s)) q where
  hasKoszulPart X := (k.hasKoszulPart X).inflate h f g hf hg
  exists_map_eq α := by
    obtain ⟨φ, ψ, e₁, e₂, k⟩ := k.exists_map_eq α
    exact ⟨f.pullbackMap (inflateMap h φ), g.pullbackMap (inflateMap h ψ),
      congrArg (inflateHomotopy h ⋙ f.pullbackHomotopy).map e₁,
      congrArg (inflateHomotopy h ⋙ g.pullbackHomotopy).map e₂,
      map_comap_inflateForm h f g hf hg k⟩

end FurtherNotions.KnorrerPush

namespace FurtherTheory

open FurtherNotions.KnorrerPush

variable {n : ℕ}

theorem slicePotential_mem : slicePotential n ∈ (sliceSpace n 1).ring := by
  have h := GSlice.comp_ofSlice_mem (potential_mem n)
  simp only [← slicePotential_toSlice, toSlice_ofSlice] at h
  exact h

/-- On `𝒳_2°` the entries of `X` below the diagonal are coordinates with translations. -/
theorem isEntryFamily_sliceSpace (n : ℕ) : IsEntryFamily (sliceSpace n 1)
    (fun a : Root n 1 => (a.col - a.row : ℕ)) (fun a z => SlicePoint.X z a.col a.row) moveX
      sliceCharacter :=
  isEntryFamily_slice (Z := sliceSpace n 1) (f := fun z => z) (ρ := fun a => a) (fun _ _ h => h)
    (fun _ _ => rfl)
    (fun a => ⟨fun h => ⟨a, h, fun _ => rfl⟩, fun ⟨_, hb, e⟩ => by rwa [funext e]⟩)
    (fun _ _ h => h) (fun _ _ _ => rfl) fun _ _ b _ _ hb => absurd ⟨b, rfl⟩ hb

theorem mem_upperSliceLocus {z : (sliceSpace n 1).Point} :
    z ∈ upperSliceLocus n ↔ ∀ a : Root n 1, SlicePoint.X z a.col a.row = 0 :=
  ⟨fun hz a => hz a.row_lt_col, fun hz i j hij => hz ⟨0, j, i, hij⟩⟩

/-- **The Knörrer functor on the slice** is the push-forward of the pullback to the points with `X`
upper triangular. -/
theorem nonempty_sliceKnorrer_iso {R : LargeHomotopyCategory (split := false) (upperSliceSpace n)
      (fun z => slicePotential n z.1) ⥤
      LargeHomotopyCategory (split := false) (sliceSpace n 1) (slicePotential n)}
    (adj : ((sliceSpace n 1).inclusion (upperSliceLocus n)).pullbackHomotopy
      (F := slicePotential n) ⊣ R) :
    Nonempty (sliceKnorrer n ≅ upperSlicePullback n ⋙ R) := by
  obtain ⟨Ψ, q, k, ⟨e⟩⟩ := exists_isKoszulFamily n
  obtain ⟨e'⟩ := k.nonempty_iso slicePotential_upper (isEntryFamily_sliceSpace n).translation
    (isEntryFamily_sliceSpace n).apply_of_ne (fun _ => mem_upperSliceLocus) slicePotential_mem adj
  exact ⟨e ≪≫ e'⟩

/-- The functors for a block, on the points with `X` and `g` block upper triangular. -/
theorem isKoszulFamily_block {s m : ℕ} {c : Fin n → ℕ} (hc : Monotone c) {h : s + m ≤ n}
    (hb : IsBlock c h) {Ψ : LargeHomotopyCategory (split := false) (reducedSpace m)
      (fun z => -reducedPotential m z) ⥤
        LargeHomotopyCategory (split := false) (sliceSpace m 1) (slicePotential m)} {q}
    (k : IsKoszulFamily ((sliceSpace m 1).inclusion (upperSliceLocus m)) (sliceProjection m)
      Ψ (𝟭 _) (fun a : Root m 1 => fun z => SlicePoint.X z a.col a.row)
          (fun a s => sliceCharacter a (strongIncl Unit m 2 s)) q) :
    IsKoszulFamily ((fullSpace c hc).inclusion (upperFullLocus c hc)) (upperFullProjection c hc)
      (Ψ ⋙ inflateHomotopy h ⋙ (hb.fullProjection hc).pullbackHomotopy)
      (inflateHomotopy h ⋙ (hb.projection hc).pullbackHomotopy)
      (fun a z => SlicePoint.X z.1 (blockRoot h a).col (blockRoot h a).row)
      (fun a s => sliceCharacter (blockRoot h a) (strongIncl Unit n 2 s)) q := by
  let u (z : (upperFullSpace c hc).Point) : (upperSliceSpace m).Point :=
    ⟨hb.fullPoint hc z.1, fun _ _ hij =>
      (show (SlicePoint.X z.1.1).BlockTriangular id from z.2) ((blockIndex h).strictMono hij)⟩
  have H := k.inflate h (i := (fullSpace c hc).inclusion (upperFullLocus c hc))
    (p := upperFullProjection c hc) (hb.fullProjection hc) (hb.projection hc) (u := u)
      (fun _ => rfl) fun _ => rfl
  have e (a : Root m 1) (g : StrongGroup Unit n 2) :
      sliceCharacter a (strongIncl Unit m 2 (blockStrong Unit 2 h g)) =
        sliceCharacter (blockRoot h a) (strongIncl Unit n 2 g) := by
    rw [← blockHom_strongIncl]
    rfl
  simp only [e] at H
  exact H

/-- **Products of Knörrer functors for three blocks** are push-forwards of the pullbacks of products
on the reduced spaces. -/
theorem nonempty_fullProduct_iso {a r : ℕ} (h : a + r ≤ n)
    {R : LargeHomotopyCategory (split := false)
        (upperFullSpace (threeBlocks a r) (monotone_threeBlocks (n := n) a r))
          (fun z => slicePotential n z.1.1) ⥤
      LargeHomotopyCategory (split := false) (threeFullSpace a r n) fun z => slicePotential n z.1}
    (adj : ((threeFullSpace a r n).inclusion
      (upperFullLocus _ (monotone_threeBlocks a r))).pullbackHomotopy
        (F := fun z => slicePotential n z.1) ⊣ R) :
    Nonempty ((sliceKnorrer a).prod ((sliceKnorrer r).prod (sliceKnorrer (n - (a + r)))) ⋙
      fullProduct h ≅ threeProduct h ⋙ upperFullPullback (monotone_threeBlocks a r) ⋙ R) := by
  obtain ⟨Ψ₁, q₁, k₁, ⟨e₁⟩⟩ := exists_isKoszulFamily a
  obtain ⟨Ψ₂, q₂, k₂, ⟨e₂⟩⟩ := exists_isKoszulFamily r
  obtain ⟨Ψ₃, q₃, k₃, ⟨e₃⟩⟩ := exists_isKoszulFamily (n - (a + r))
  obtain ⟨k, hk⟩ := exists_isEntryFamily_three h
  have hc := monotone_threeBlocks (n := n) a r
  have H := ((isKoszulFamily_block hc (isBlock_left h) k₁).tensor
    ((isKoszulFamily_block hc (isBlock_middle h) k₂).tensor
      (isKoszulFamily_block hc (isBlock_right h) k₃))).ofPotentialEq
        (slicePotential_three h) (neg_reducedPotential_three h)
  obtain ⟨e⟩ := H.nonempty_iso (τ := k)
    (fun z => slicePotential_upper ((upperFullInclusion _ _).toFun z))
    (by
      rintro (i | i | i)
      exacts [hk.translation (.inl i), hk.translation (.inr (.inl i)),
        hk.translation (.inr (.inr i))])
    (by
      rintro (i | i | i) b hb
      exacts [hk.apply_of_ne (.inl i) b hb, hk.apply_of_ne (.inr (.inl i)) b hb,
        hk.apply_of_ne (.inr (.inr i)) b hb])
    (fun z => (mem_upperFullLocus_three h).trans (by simp only [Sum.forall]; rfl))
    ⟨_, slicePotential_mem, rfl⟩ adj
  exact ⟨Functor.isoWhiskerRight (NatIso.prod e₁ (NatIso.prod e₂ e₃)) (fullProduct h) ≪≫ e⟩

end FurtherTheory

end
