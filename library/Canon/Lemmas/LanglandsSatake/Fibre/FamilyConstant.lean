import Canon.Lemmas.LanglandsSatake.Fibre.Constant
import Canon.Lemmas.LanglandsSatake.Fibre.PushCover

/-!
# Charts that are products with the base give a constant direct image

Let `π : T ⟶ S` be a map to a base on which inverse image from the point is full and faithful, and
`M` an object over `T` vanishing on an open `W₀`. Suppose that over each of finitely many opens
`W i`, covering `T` with `W₀`, it is the direct image from a product `V i ×_k S` of an object
pulled back from `V i`, and that the members of the cover meet each product in products. Then the
direct image of `M` to `S` is constant.

## Main results

* `LanglandsSatake.nonempty_openExtension_pull`: extensions from opens pulled back.
* `LanglandsSatake.constant_push_of_charts`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

open ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- Inverse image commutes with extension from an open. -/
theorem nonempty_openExtension_pull {X Y : SmoothVariety k} (q : X ⟶ Y) (V : Y.obj.left.Opens)
    (M : H Y) : Nonempty ((O.pull q).obj ((openExtension O V).obj M) ≅
      (openExtension O (toSchemeHom q ⁻¹ᵁ V)).obj ((O.pull q).obj M)) := by
  obtain ⟨b⟩ := O.baseChange (restrictHom q V _ le_rfl) (openInclusion X _) (openInclusion Y V) q
    (Operations.isPullback_restrictHom q V).flip
  obtain ⟨c⟩ := O.pullComp (restrictHom q V _ le_rfl) (openInclusion Y V)
  obtain ⟨d⟩ := O.pullComp (openInclusion X (toSchemeHom q ⁻¹ᵁ V)) q
  exact ⟨b.app _ ≪≫ (O.push _).mapIso (c.app M ≪≫
    (eqToIso (congrArg O.pull (restrictHom_comp q V _ le_rfl))).app M ≪≫ (d.app M).symm)⟩

/-- Direct image commutes with extension from an open. -/
theorem nonempty_openExtension_push {X Y : SmoothVariety k} (j : X ⟶ Y) (U : Y.obj.left.Opens)
    (M : H X) : Nonempty ((openExtension O U).obj ((O.push j).obj M) ≅
      (O.push j).obj ((openExtension O (toSchemeHom j ⁻¹ᵁ U)).obj M)) := by
  obtain ⟨b⟩ := O.nonempty_push_pull j U
  obtain ⟨c⟩ := O.pushComp (restrictHom j U _ le_rfl) (openInclusion Y U)
  obtain ⟨d⟩ := O.pushComp (openInclusion X (toSchemeHom j ⁻¹ᵁ U)) j
  exact ⟨(O.push _).mapIso (b.app M) ≪≫ c.app _ ≪≫
    (eqToIso (congrArg O.push (restrictHom_comp j U _ le_rfl))).app _ ≪≫ (d.app _).symm⟩

variable {S T : SmoothVariety k} [(O.pull (toPoint S)).Full] (π : T ⟶ S) {M : H T}
  (W₀ : T.obj.left.Opens) (hM : O.vanishesOn T W₀ M) {κ : Type*} [Finite κ]
  (W : κ → T.obj.left.Opens) {T₁ V : κ → SmoothVariety k}
  (j : ∀ i, T₁ i ⟶ restrictOpen T (W i)) (q : ∀ i, T₁ i ⟶ V i) (Z : ∀ i, H (V i))
  (hsq : ∀ i, IsPullback (toSchemeHom (q i))
    (toSchemeHom (j i ≫ openInclusion T (W i) ≫ π)) (toSchemeHom (toPoint (V i)))
    (toSchemeHom (toPoint S)))
  (e : ∀ i, Nonempty ((O.pull (openInclusion T (W i))).obj M ≅
    (O.push (j i)).obj ((O.pull (q i)).obj (Z i))))
  (hprod : ∀ i (U : T.obj.left.Opens), U = W₀ ∨ U ∈ Set.range W → ∃ V',
    toSchemeHom (j i ≫ openInclusion T (W i)) ⁻¹ᵁ U = toSchemeHom (q i) ⁻¹ᵁ V')
  (hcover : ∀ p, p ∈ W₀ ∨ ∃ i, p ∈ W i)

include hM hsq e hprod hcover in
/-- **Charts that are products give a constant direct image.** -/
theorem constant_push_of_charts : constantObjects O S ((O.push π).obj M) := by
  have := isTriangulated_constantObjects O (S := S)
  let G : Set T.obj.left.Opens := {U | (U ≤ W₀ ∨ ∃ i, U ≤ W i) ∧
    ∀ i, ∃ V', toSchemeHom (j i ≫ openInclusion T (W i)) ⁻¹ᵁ U = toSchemeHom (q i) ⁻¹ᵁ V'}
  refine push_of_cover O π (constantObjects O S) (fun o : Option κ => o.elim W₀ W) (fun p => ?_) G
    (fun U hU U' hU' => ⟨hU.1.imp inf_le_of_left_le fun ⟨i, h⟩ => ⟨i, inf_le_of_left_le h⟩,
      fun i => ?_⟩) (fun o => ?_) M fun U hU => ?_
  · exact (hcover p).elim (fun h => ⟨none, h⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
  · obtain ⟨V', h⟩ := hU.2 i
    obtain ⟨V'', h'⟩ := hU'.2 i
    exact ⟨V' ⊓ V'', by rw [Scheme.Hom.preimage_inf, h, h', Scheme.Hom.preimage_inf]⟩
  · cases o with
    | none => exact ⟨Or.inl le_rfl, fun i => hprod i _ (Or.inl rfl)⟩
    | some i₀ => exact ⟨Or.inr ⟨i₀, le_rfl⟩, fun i => hprod i _ (Or.inr ⟨i₀, rfl⟩)⟩
  rcases hU.1 with h | ⟨i, h⟩
  · exact (constantObjects O S).prop_of_iso (IsZero.isoZero
      ((O.push π).map_isZero ((O.push _).map_isZero (O.vanishesOn_mono h hM)))).symm
      (constantObjects O S).prop_zero
  · obtain ⟨V', hV'⟩ := hU.2 i
    obtain ⟨c⟩ := nonempty_openExtension_comp O M (W i) U
    obtain ⟨ei⟩ := e i
    obtain ⟨d⟩ := O.pushComp (j i) (openInclusion T (W i))
    obtain ⟨a⟩ := nonempty_openExtension_push O (j i ≫ openInclusion T (W i)) U
      ((O.pull (q i)).obj (Z i))
    obtain ⟨b⟩ := nonempty_openExtension_pull O (q i) V' (Z i)
    refine prop_push_of_comp O (constantObjects O S) (j i ≫ openInclusion T (W i)) π
      (Category.assoc _ _ _) ((O.pull (q i)).obj ((openExtension O V').obj (Z i)))
      (eqToIso (by rw [inf_eq_right.2 h]) ≪≫ c.symm ≪≫
        (openExtension O U).mapIso ((O.push _).mapIso ei ≪≫ d.app _) ≪≫ a ≪≫
        (O.push _).mapIso (eqToIso (by rw [hV']) ≪≫ b.symm)) ?_
    exact constant_push_of_product O (q i) (j i ≫ openInclusion T (W i) ≫ π) (hsq i) _

end LanglandsSatake

end
