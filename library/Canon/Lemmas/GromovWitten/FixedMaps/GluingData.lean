/-
The data from which a fixed stable map is put together.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Renumbering
import Canon.Lemmas.GromovWitten.FixedMaps.Stabilizer
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral

/-!
# The automorphisms of an assembled map

A stable map with numbered vertices and covers is put together from a numbered graph and curves at
its vertices, and only in one way up to isomorphisms.  So an automorphism of the map consists of a
renumbering of the graph that keeps the isomorphism classes of the curves, of automorphisms of the
curves, and of deck transformations of the covers.

## Main definitions

* `GromovWitten.FixedMaps.GluingData`: the points of the products of moduli spaces.

## Main results

* `GromovWitten.FixedMaps.GluingData.card_stabilizer`: the automorphisms that keep the numbering.
* `GromovWitten.FixedMaps.IsAssembly.card_automorphisms`: all automorphisms.
-/

open Function MulAction Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ}

/-- The data from which a fixed map with numbered vertices and covers is put together: a numbered
graph, the vertices of the marked points, and isomorphism classes of curves at the vertices. -/
abbrev GluingData (g d h n a b e : ℕ) : Type 1 :=
  Σ p : FixedGraph g d h a b e × (Fin n → Fin a ⊕ Fin b),
    ∀ v, Moduli (p.1.genus v) (numPoints p.1 p.2 v)

/-- The data `t` give the stable map `f` with the numbering `ν`. -/
def GluingData.Gives (t : GluingData g d h n a b e) {f : StableMap g (h + n) d}
    (ν : f.Numbering a b e) : Prop :=
  ∃ C i j, (∀ v, .mk (C v) = t.2 v) ∧ IsAssembly t.1.1 t.1.2 C f i j ∧
    HasNumbering ν t.1.1 t.1.2 C i j

variable {t t' : GluingData g d h n a b e} {f : StableMap g (h + n) d} {ν ν' : f.Numbering a b e}

namespace GluingData

/-- A numbered map is given by one set of data. -/
theorem Gives.eq (ht : t.Gives ν) (ht' : t'.Gives ν) : t = t' := by
  obtain ⟨⟨Γ, m⟩, x⟩ := t
  obtain ⟨⟨Γ', m'⟩, x'⟩ := t'
  obtain ⟨C, i, j, hC, hA, hν⟩ := ht
  obtain ⟨C', i', j', hC', hA', hν'⟩ := ht'
  obtain ⟨rfl, rfl⟩ := hν.graph_eq hν' hA hA'
  congr 1
  ext v
  by_cases hv : IsPoint Γ m v
  · have : Subsingleton (Moduli (Γ.genus v) (numPoints Γ m v)) := by
      rw [hA.genus_eq_zero hv, numPoints, if_pos hv]
      exact subsingleton_moduli_zero_three
    exact Subsingleton.elim _ _
  · obtain ⟨φ, hφ, -⟩ := hν.exists_isNodalIso hν' hA hA' hv
    exact (hC v).symm.trans ((mk_eq_mk_iff.2 ⟨φ, hφ⟩).trans (hC' v))

/-- The data do not change if an automorphism changes the numbering. -/
theorem Gives.smul (ht : t.Gives ν) (σ : f.automorphisms) : t.Gives (σ • ν) := by
  obtain ⟨C, i, j, hC, hA, hν⟩ := ht
  obtain ⟨H, hH, hσ⟩ := σ.2
  have := hA.map hH
  rw [hσ] at this
  exact ⟨C, _, _, hC, this, hν.smul σ⟩

/-- The numberings with the same data differ by an automorphism. -/
theorem Gives.mem_orbit (ht : t.Gives ν) (ht' : t.Gives ν') : ν ∈ orbit f.automorphisms ν' := by
  obtain ⟨C, i, j, hC, hA, hν⟩ := ht
  obtain ⟨C', i', j', hC', hA', hν'⟩ := ht'
  choose φ hφ using fun v => mk_eq_mk_iff.1 ((hC' v).trans (hC v).symm)
  obtain ⟨H, hH, hi, hj⟩ := hA'.exists_isIso hA (φ := fun v => (φ v).toEquiv) fun v _ =>
    ⟨φ v, hφ v, rfl⟩
  refine ⟨⟨H.toEquiv, H, hH, rfl⟩, (hν'.smul _).unique ⟨fun k z => ?_, fun s => ?_,
    fun v hv x => ?_⟩ (hA'.map hH)⟩
  · exact (congrArg _ (hj k z)).trans (hν.cover k z)
  · rw [comp_apply, hj]
    exact hν.ends s
  · rw [comp_apply, hi v hv]
    exact hν.curve v hv _

/-- **The automorphisms that keep the numbering** are those of the curves and the covers. -/
theorem card_stabilizer {p : FixedGraph g d h a b e × (Fin n → Fin a ⊕ Fin b)}
    {C : ∀ v, StableNodalCurve (p.1.genus v) (numPoints p.1 p.2 v)}
    (ht : Gives ⟨p, fun v => .mk (C v)⟩ ν) : Nat.card (stabilizer f.automorphisms ν) =
      (∏ v, Nat.card (automorphisms (C v))) * ∏ k, (p.1.degree k : ℕ) := by
  classical
  obtain ⟨C', i, j, hC, hA, hν⟩ := ht
  choose φ hφ using fun v => mk_eq_mk_iff.1 (hC v).symm
  have hA' := hA.comp (φ := fun v => (φ v).toEquiv) fun v _ => ⟨φ v, hφ v, rfl⟩
  have key {g' n' : ℕ} (B : StableNodalCurve g' n') (hg : g' = 0) (hn : n' = 3) :
      Nat.card (automorphisms B) = 1 := by
    subst hg hn
    exact (automorphismCount_eq_card (smooth_of_zero_three B).1).symm.trans
      (automorphismCount_zero_three B)
  have h1 : ∏ v : {v // IsPoint p.1 p.2 v}, Nat.card (automorphisms (C v)) = 1 :=
    Finset.prod_eq_one fun v _ => key _ (hA.genus_eq_zero v.2) (if_pos v.2)
  rw [HasNumbering.card_stabilizer ⟨hν.cover, hν.ends, fun v hv x => hν.curve v hv _⟩ hA',
    ← Fintype.prod_subtype_mul_prod_subtype (IsPoint p.1 p.2) fun v =>
      Nat.card (automorphisms (C v)), h1, one_mul]

/-- The data for other numbers. -/
theorem Gives.renumber {ρ : Renumbering a b e} {Γ Γ' : FixedGraph g d h a b e}
    {m m' : Fin n → Fin a ⊕ Fin b} (hρ : IsRenumbering ρ Γ m Γ' m')
    {x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)}
    (ht : Gives ⟨(Γ', m'), hρ.homeomorph x⟩ ν) :
    Gives ⟨(Γ, m), x⟩ ((ρ.1.trans ν.1, ρ.2.1.trans ν.2.1, ρ.2.2.trans ν.2.2) :
      f.Numbering a b e) := by
  obtain ⟨C', i, j, hC', hA, hν⟩ := ht
  obtain ⟨C, rfl⟩ : ∃ C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v),
      (fun v => Moduli.mk (C v)) = x := ⟨fun v => (x v).out, funext fun v => Quot.out_eq _⟩
  choose φ hφ using fun v => (relabelModuli_mk_eq_iff _ _).1
    ((hρ.homeomorph_apply _ v).symm.trans (hC' (ρ.vertex v)).symm)
  exact ⟨C, _, _, fun v => rfl, hρ.isAssembly hA φ hφ, hρ.hasNumbering hν fun v => (φ v).toEquiv⟩

/-- **The numberings with the same data** are those that differ by a renumbering of the graph which
keeps the curves. -/
theorem Gives.renumber_iff (ht : t.Gives ν) (ρ : Renumbering a b e) :
    t.Gives ((ρ.1.trans ν.1, ρ.2.1.trans ν.2.1, ρ.2.2.trans ν.2.2) : f.Numbering a b e) ↔
      ∃ hρ : IsRenumbering ρ t.1.1 t.1.2 t.1.1 t.1.2, hρ.homeomorph t.2 = t.2 := by
  obtain ⟨⟨Γ, m⟩, x⟩ := t
  refine ⟨fun ht' => ?_, fun ⟨hρ, hx⟩ => renumber hρ (hx.symm ▸ ht)⟩
  obtain ⟨Γ', m', hρ⟩ := exists_isRenumbering ρ⁻¹ Γ m
  replace hρ := inv_inv ρ ▸ hρ.symm
  obtain ⟨y, rfl⟩ := hρ.homeomorph.surjective x
  obtain ⟨h, hy⟩ := Sigma.mk.inj_iff.1 ((renumber hρ ht).eq ht')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨hρ, congrArg _ (eq_of_heq hy).symm⟩

end GluingData

/-- **The automorphisms of an assembled map** consist of a renumbering of the graph that keeps the
curves, of automorphisms of the curves, and of deck transformations of the covers. -/
theorem IsAssembly.card_automorphisms {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
    {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
    (hA : IsAssembly Γ m C f i j) : Nat.card f.automorphisms =
      Nat.card {ρ : Renumbering a b e // ∃ hρ : IsRenumbering ρ Γ m Γ m,
        hρ.homeomorph (fun v => .mk (C v)) = fun v => .mk (C v)} *
      ((∏ v, Nat.card (automorphisms (C v))) * ∏ k, (Γ.degree k : ℕ)) := by
  obtain ⟨ν, hν⟩ := hA.exists_hasNumbering
  have ht : GluingData.Gives ⟨(Γ, m), fun v => .mk (C v)⟩ ν := ⟨C, i, j, fun v => rfl, hA, hν⟩
  let E : Renumbering a b e ≃ f.Numbering a b e :=
    (Equiv.equivCongr (.refl _) ν.1).prodCongr
      ((Equiv.equivCongr (.refl _) ν.2.1).prodCongr (Equiv.equivCongr (.refl _) ν.2.2))
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup f.automorphisms ν), Nat.card_prod,
    GluingData.card_stabilizer ht]
  congr 1
  refine (Nat.card_congr (E.subtypeEquiv fun ρ => ?_)).symm
  rw [← ht.renumber_iff ρ]
  refine ⟨fun h => GluingData.Gives.mem_orbit h ht, ?_⟩
  rintro ⟨σ, hσ⟩
  exact (congrArg (GluingData.Gives _) hσ).mp (ht.smul σ)

end GromovWitten.FixedMaps
