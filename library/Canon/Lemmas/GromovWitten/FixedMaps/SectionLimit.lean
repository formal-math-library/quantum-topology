/-
Converging sections of pulled back line bundles.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections

/-!
# Converging sections of pulled back line bundles

The sections of the pull backs of a line bundle on two stable maps that are put together along one
numbered graph correspond to each other.  So they converge when their coordinates do.

## Main result

* `GromovWitten.FixedMaps.tendsto_section_iff`
-/

open Filter Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b} {l : ℤ}
  {A D : AssembledMap Γ m}

/-- A section over one assembled map gives one over each other. -/
theorem exists_section_extend (h : ∀ v, (A.part v).carrier → (D.part v).carrier)
    (σ' : lineSections D.map.curve.node D.map.toFun l) :
    ∃ σ : lineSections A.map.curve.node A.map.toFun l,
      (∀ b y, σ.1 b y = σ'.1 b (A.extend D h y)) ∧
        A.isAssembly.sectionCoordinates l σ = D.isAssembly.sectionCoordinates l σ' := by
  obtain ⟨σ, hc, hσ⟩ := A.isAssembly.exists_section (l := l)
    (fun v => D.isAssembly.sectionValue l v σ') (fun k b z => σ'.1 b (D.cover k z))
    (D.isAssembly.comp_cover_mem σ'.2) fun s => by
      rw [D.isAssembly.sectionValue_eq σ' (.inr ⟨s, rfl, rfl⟩), isRight_slotVertex]
  refine ⟨σ, fun b y => ?_, Prod.ext (funext hc) (funext₂ fun k r => ?_)⟩
  · obtain ⟨⟨⟨v, hv⟩, x⟩ | ⟨k, z⟩, rfl⟩ := A.isAssembly.bijective.2 y
    · refine Eq.trans ?_ (congrArg (σ'.1 b) (A.extend_curve D h hv x)).symm
      by_cases hb : v.isRight = b
      · subst hb
        exact (A.isAssembly.sectionValue_eq σ (.inl ⟨hv, x, rfl⟩)).symm.trans
          ((hc v).trans (D.isAssembly.sectionValue_eq σ' (.inl ⟨hv, _, rfl⟩)))
      · have h1 : endPoint v.isRight = framePole b := by
          rw [← framePole_not, Bool.not_eq.2 hb]
        rw [(σ'.2.1 b _).2 (((D.isAssembly.curve v hv).2.2 _).trans h1)]
        exact (σ.2.1 b _).2 (((A.isAssembly.curve v hv).2.2 _).trans h1)
    · exact (hσ k b z).trans (congrArg (σ'.1 b) (A.extend_cover D h k z)).symm
  · exact congrArg (Polynomial.coeff · (r : ℤ).toNat) (Polynomial.funext fun z =>
      (A.isAssembly.eval_sectionPolynomial σ k z).trans ((hσ k false z).trans
        (D.isAssembly.eval_sectionPolynomial σ' k z).symm))

/-- **Sections over assembled maps converge** when their coordinates do. -/
theorem tendsto_section_iff (hl : e = 0 ∨ 0 < l) {D : ℕ → AssembledMap Γ m}
    (h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (x : ∀ k, lineSections (D k).map.curve.node (D k).map.toFun l)
    (x₀ : lineSections A.map.curve.node A.map.toFun l) :
    (∀ b y, Tendsto (fun k => (x k).1 b (A.extend (D k) (fun v => h v k) y)) atTop
        (𝓝 (x₀.1 b y))) ↔
      Tendsto (fun k => (D k).isAssembly.sectionCoordinates l (x k)) atTop
        (𝓝 (A.isAssembly.sectionCoordinates l x₀)) := by
  choose y hy hy' using fun k => exists_section_extend (A := A) (fun v => h v k) (x k)
  let E := LinearEquiv.ofBijective _ (A.isAssembly.bijective_sectionCoordinates hl)
  have : FiniteDimensional ℂ (lineSections A.map.curve.node A.map.toFun l) :=
    .of_injective E.toLinearMap E.injective
  simp only [← hy, ← hy']
  have h1 : (∀ b z, Tendsto (fun k => (y k).1 b z) atTop (𝓝 (x₀.1 b z))) ↔
      Tendsto y atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    exact forall_congr' fun b => tendsto_pi_nhds.symm
  rw [h1]
  exact E.toContinuousLinearEquiv.toHomeomorph.isInducing.tendsto_nhds_iff

end GromovWitten.FixedMaps
