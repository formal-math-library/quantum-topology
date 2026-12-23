import Canon.Lemmas.LanglandsStatement.Semipurity.SupportedSections

/-!
# Extensions with supports as modules over the functions of a chart

For a ring map `ψ` from a commutative ring `A` to the sections of the sheaf of rings over an open
`W`, the extensions with supports over the opens `V ≤ W` are modules over `A`, and restriction and
the connecting maps of the support steps are linear.

## Main definitions

* `Semipurity.ChartExt`: the module over `A`.
* `Semipurity.chartRes`, `Semipurity.chartConnecting`: its linear maps.
-/

universe t w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite SheafOfModules LanglandsStatement

noncomputable section

namespace Semipurity

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{w} (SheafOfModules.{u} R)] {A : Type t} [CommRing A] {W : Opens X}

/-- Extensions with supports over an open of a chart, as a module over the ring of the chart. -/
def ChartExt (_ψ : A →+* R.obj.obj (op W)) {V : Opens X} (_hV : V ≤ W) {Y : Set X}
    (hY : IsLocallyClosed Y) (O : SheafOfModules.{u} R) (q : ℕ) : Type w :=
  LocalExt V hY O q

variable {ψ : A →+* R.obj.obj (op W)} {V : Opens X} {hV : V ≤ W} {Y : Set X}
  {hY : IsLocallyClosed Y} {O : SheafOfModules.{u} R} {q : ℕ}

instance : AddCommGroup (ChartExt ψ hV hY O q) :=
  inferInstanceAs (AddCommGroup (LocalExt V hY O q))

instance : Module (R.obj.obj (op V)) (ChartExt ψ hV hY O q) :=
  inferInstanceAs (Module (R.obj.obj (op V)) (LocalExt V hY O q))

instance : Module A (ChartExt ψ hV hY O q) :=
  Module.compHom _ ((R.obj.map (homOfLE hV).op).hom.comp ψ)

theorem chartExt_smul (a : A) (α : ChartExt ψ hV hY O q) :
    a • α = R.obj.map (homOfLE hV).op (ψ a) • α :=
  rfl

omit [HasExt.{w} (SheafOfModules.{u} R)] in
/-- Restriction of operators in two steps. -/
theorem map_map_homOfLE {V' : Opens X} (h : V' ≤ V) (hV : V ≤ W) (s : R.obj.obj (op W)) :
    R.obj.map (homOfLE h).op (R.obj.map (homOfLE hV).op s) =
      R.obj.map (homOfLE (h.trans hV)).op s :=
  (ConcreteCategory.congr_hom (R.obj.map_comp (homOfLE hV).op (homOfLE h).op) s).symm

omit [HasExt.{w} (SheafOfModules.{u} R)] in
/-- Restriction of operators along the identity. -/
theorem map_homOfLE_rfl (s : R.obj.obj (op W)) : R.obj.map (homOfLE (le_refl W)).op s = s :=
  ConcreteCategory.congr_hom (R.obj.map_id (op W)) s

/-- An operator with the commutation relation of a derivation obeys the Leibniz rule. -/
theorem smul_smul_chartExt {D : R.obj.obj (op W)} {δ : A → A}
    (hD : ∀ a, D * ψ a = ψ a * D + ψ (δ a)) (a : A) (α : ChartExt ψ hV hY O q) :
    R.obj.map (homOfLE hV).op D • a • α =
      a • R.obj.map (homOfLE hV).op D • α + δ a • α := by
  simp only [chartExt_smul, smul_smul, ← map_mul, hD, map_add, add_smul]

/-- Restriction, linear over the ring of the chart. -/
def chartRes {V' : Opens X} {hV' : V' ≤ W} (h : V' ≤ V) :
    ChartExt ψ hV hY O q →ₗ[A] ChartExt ψ hV' hY O q where
  toFun := localExtRes h
  map_add' := map_add _
  map_smul' a α := (localExtRes_smul h _ α).trans (congrArg (· • _) (map_map_homOfLE h hV (ψ a)))

theorem chartRes_res {V' V'' : Opens X} {hV' : V' ≤ W} {hV'' : V'' ≤ W} (h : V'' ≤ V')
    (h' : V' ≤ V) (α : ChartExt ψ hV hY O q) :
    chartRes (hV' := hV'') h (chartRes (hV' := hV') h' α) =
      chartRes (hV' := hV'') (h.trans h') α :=
  localExtRes_res h h' α

theorem chartRes_smul {V' : Opens X} {hV' : V' ≤ W} (h : V' ≤ V) (s : R.obj.obj (op W))
    (α : ChartExt ψ hV hY O q) :
    chartRes (hV' := hV') h (R.obj.map (homOfLE hV).op s • α) =
      R.obj.map (homOfLE hV').op s • chartRes (hV' := hV') h α :=
  (localExtRes_smul h _ α).trans (congrArg (· • _) (map_map_homOfLE h hV s))

variable {Y' : Set X} {hY' : IsLocallyClosed Y'} (hc : coborder Y ⊆ coborder Y')
  (he : closure Y' ⊆ closure Y) (hsub : Y' ⊆ Y) {V' : Opens X} {hV' : V' ≤ W} (h : V' ≤ V)
  (hd : ∀ x ∈ Y', x ∉ V') (hu : ∀ x ∈ Y, x ∈ V → x ∈ Y' ∨ x ∈ V')

/-- The connecting map, linear over the ring of the chart. -/
def chartConnecting : ChartExt ψ hV' hY O q →ₗ[A] ChartExt ψ hV hY' O (q + 1) where
  toFun := localExtConnecting hc he hsub h hd hu
  map_add' := map_add _
  map_smul' a α := (congrArg (fun r => localExtConnecting (hY' := hY') hc he hsub h hd hu (r • _))
    (map_map_homOfLE h hV (ψ a)).symm).trans (localExtConnecting_smul hc he hsub h hd hu _ α)

theorem chartConnecting_smul (s : R.obj.obj (op W)) (α : ChartExt ψ hV' hY O q) :
    chartConnecting (hY' := hY') (hV := hV) hc he hsub h hd hu
        (R.obj.map (homOfLE hV').op s • α) =
      R.obj.map (homOfLE hV).op s •
        chartConnecting (hY' := hY') (hV := hV) hc he hsub h hd hu α :=
  (congrArg (fun r => localExtConnecting (hY' := hY') hc he hsub h hd hu (r • _))
    (map_map_homOfLE h hV s).symm).trans (localExtConnecting_smul hc he hsub h hd hu _ α)

/-- The connecting map commutes with restriction. -/
theorem chartConnecting_res {U' U : Opens X} {hU' : U' ≤ W} {hU : U ≤ W} (k : U' ≤ U)
    (kd : ∀ x ∈ Y', x ∉ U') (ku : ∀ x ∈ Y, x ∈ U → x ∈ Y' ∨ x ∈ U') (l' : U' ≤ V') (l : U ≤ V)
    (α : ChartExt ψ hV' hY O q) :
    chartConnecting (hY' := hY') (hV := hU) hc he hsub k kd ku (chartRes (hV' := hU') l' α) =
      chartRes (hV' := hU) l (chartConnecting (hY' := hY') (hV := hV) hc he hsub h hd hu α) :=
  localExtConnecting_res hc he hsub h hd hu k kd ku l' l α

end Semipurity
