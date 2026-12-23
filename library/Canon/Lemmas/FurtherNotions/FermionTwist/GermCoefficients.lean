import Canon.Lemmas.FurtherNotions.FermionTwist.ObjectSpinors

/-!
# Coefficients of pullbacks of spinors

## Main results

* `FurtherNotions.IsPullback.comp`: the pullback of functions along the composite of two germs.
* `FurtherNotions.isMultipleAt_of_isPullback`: the coefficients of the pullback of a spinor along the
  germ of an isometry.
* `FurtherNotions.hasCoreCoefficient_of_isPullback`: those of its pullback to the core of an object.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

/-- The pullback of functions along the composite of two germs. -/
theorem IsPullback.comp {L M N : Supermanifold.{0}} {A : Set L.space} {B : Set M.space}
    {C : Set N.space} {ψ : Germ B C} {φ : Germ A B} {U : Opens N.space} {b : N.functions U}
    {V : Opens M.space} {b' : M.functions V} (hψ : ψ.IsPullback b b') {O : Opens L.space}
    {c : L.functions O} (hφ : φ.IsPullback b' c) : (ψ.comp φ).IsPullback b c := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨l, rfl⟩ := Quot.exists_rep φ
  obtain ⟨W₁, h₁, h₁', hB, e₁⟩ := Germ.isPullback_mk_iff.1 hψ
  obtain ⟨W₂, h₂, h₂', hA, e₂⟩ := Germ.isPullback_mk_iff.1 hφ
  have hd : (κ.1.comp l.1).domain ≤ l.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 hx).1
  let F := l.1.map.comp (L.inclusion hd)
  have hF : ∀ x, F x ∈ κ.1.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  let G := F.lift hF
  let D : Opens (κ.1.comp l.1).domain := Opens.comap F.toContinuousMap W₁
  have hD : D ≤ Opens.comap (κ.1.map.comp G).toContinuousMap U := fun x hx => by
    obtain ⟨y, hy, e⟩ := h₁' hx
    obtain rfl : y = G x := Subtype.ext e
    exact hy
  have key : (L.sub (κ.1.comp l.1).domain).restrict hD ((κ.1.map.comp G).pullback U b) =
      F.pullTo (fun x hx => h₁ hx : D ≤ Opens.comap F.toContinuousMap V) b' := by
    have e := congrArg (F.pullTo (le_refl D)) e₁
    have k₁ := congrArg (fun k : SuperCommAlgebra.Hom _ _ => k b')
      (F.pullTo_comp_restrict (le_refl D) h₁)
    have k₂ := congrArg (fun k : SuperCommAlgebra.Hom _ _ => k (κ.1.map.pullback U b))
      (F.pullTo_comp_restrict (le_refl D) h₁')
    refine Eq.trans ?_ ((k₂.symm.trans e.symm).trans k₁)
    exact (G.pullback_sub (κ.1.map.pullback U b) hD).trans
      (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k (κ.1.map.pullback U b))
        (Hom.pullTo_congr (incl_comp_lift F hF) _ _))
  refine Germ.isPullback_mk_iff.2 ⟨W₂ ⊓ subImage D, inf_le_left.trans h₂, ?_, ?_, ?_⟩
  · rintro _ ⟨-, x, hx, rfl⟩
    exact ⟨x, hD hx, rfl⟩
  · exact fun x hx => ⟨hA hx, ⟨x, LocalHom.mem_domain_comp.2
      ⟨l.2.1 hx, κ.2.1 (l.2.2 ⟨_, hx, rfl⟩)⟩⟩, hB (l.2.2 ⟨_, hx, rfl⟩), rfl⟩
  · have k := congrArg (L.restrict (inf_le_right : W₂ ⊓ subImage D ≤ subImage D)) key
    have k' := congrArg (L.restrict (inf_le_left : W₂ ⊓ subImage D ≤ W₂)) e₂
    rw [L.restrict_restrict, L.restrict_restrict] at k'
    refine k'.trans (Eq.trans ?_ (k.symm.trans (L.restrict_restrict _ _ _)))
    exact (restrict_pullback_inclusion hd l.1.map b' _ rfl _).trans (L.restrict_restrict _ _ _).symm

/-- A function on an open part that is a multiple of another one there. -/
theorem isMultipleAt_of_sub {M : Supermanifold.{0}} {D : Opens M.space} {U : Opens (M.sub D).space}
    {V V' W : Opens M.space} {a : (M.sub D).functions U} {θ : M.functions V} {x : D} {r : ℝ}
    (h : IsMultipleAt a ((M.incl D).pullback V θ) x r) {b : M.functions V'} (hW : W ≤ V')
    (hW' : W ≤ subImage U) (hx : x.1 ∈ W) (e : M.restrict hW b = M.restrict hW' a) :
    IsMultipleAt b θ x.1 r := by
  obtain ⟨O, h₁, h₂, hxO, e'⟩ := h
  have hO : subImage O ≤ subImage U := image_mono h₁
  have hO' : subImage O ≤ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact h₂ hy
  have e'' : M.restrict hO a = r • M.restrict hO' θ :=
    e'.trans (congrArg (r • ·) (M.restrict_restrict _ _ _))
  refine ⟨W ⊓ subImage O, inf_le_left.trans hW, inf_le_right.trans hO', ⟨hx, x, hxO, rfl⟩, ?_⟩
  rw [← M.restrict_restrict inf_le_left hW, e, M.restrict_restrict,
    ← M.restrict_restrict inf_le_right hO, e'', map_smul, M.restrict_restrict]

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} {Y : LineFamily S}
  {A : Set Y.total.space} {U : Opens Y.total.space} {b : Y.total.functions U} {r : ℝ}

/-- The coefficients of the pullback of a spinor along the germ of an isometry over the point. -/
theorem isMultipleAt_of_isPullback [Subsingleton S'.space] (hS : S'.oddDim = 0) {Y' : LineFamily S'}
    {A' : Set Y'.total.space} {φ : Germ A' A} (hφ : LineFamily.IsIsometricGerm f Y' Y φ)
    {V : Opens Y'.total.space} {b' : Y'.total.functions V} (h : φ.IsPullback b b') (x : A')
    (hr : IsMultipleAt b (nearChart Y (φ.toFun x)).coords.odd (φ.toFun x) r) :
    IsMultipleAt b' (nearChart Y' x).coords.odd x (germSign φ x • r) := by
  obtain ⟨κ, rfl, hκ⟩ := hφ
  obtain ⟨W, hW, hW', hA, e⟩ := Germ.isPullback_mk_iff.1 h
  rw [units_smul_eq]
  exact isMultipleAt_of_sub (x := ⟨x.1, κ.2.1 x.2⟩) (IsMultipleAt.trans
    (IsMultipleAt.pullback κ.1.map hr) ((hasSign_germSign hκ x).isMultipleAt hS)) hW hW' (hA x.2) e

/-- The coefficients of the pullback of a spinor to the core of an object over the point. -/
theorem hasCoreCoefficient_of_isPullback [Subsingleton S'.space] (hS : S'.oddDim = 0)
    {Y' : LineObject S'} {φ : Germ (range Y'.incl) A}
    (hφ : LineFamily.IsIsometricGerm f Y'.toLineFamily Y φ) (hU : A ⊆ U) {a : Y'.core.functions ⊤}
    (h : (φ.comp Y'.inclGerm).IsPullback b a) (y : Y'.core.space)
    (hr : IsMultipleAt b (nearChart Y (φ.toFun ⟨Y'.incl y, y, rfl⟩)).coords.odd
      (φ.toFun ⟨Y'.incl y, y, rfl⟩) r) :
    HasCoreCoefficient Y' a y (germSign φ ⟨Y'.incl y, y, rfl⟩ • r) := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  let V := subImage (Opens.comap κ.1.map.toContinuousMap U)
  have hV : range Y'.incl ⊆ V := fun x hx => ⟨⟨x, κ.2.1 hx⟩, hU (κ.2.2 ⟨_, hx, rfl⟩), rfl⟩
  let b' : Y'.total.functions V := κ.1.map.pullback U b
  have hb : Germ.IsPullback (Quot.mk _ κ : Germ (range Y'.incl) A) b b' :=
    Germ.isPullback_mk_iff.2 ⟨V, le_rfl, le_rfl, hV, rfl⟩
  have hV' : ⊤ ≤ Opens.comap Y'.incl.toContinuousMap V := fun y _ => hV ⟨y, rfl⟩
  obtain rfl := (IsPullback.comp hb (Y'.isPullback_inclGerm hV' b')).unique h
  exact .of_isMultipleAt hV' (isMultipleAt_of_isPullback hS hφ hb ⟨Y'.incl y, y, rfl⟩ hr)

end FurtherNotions

end
