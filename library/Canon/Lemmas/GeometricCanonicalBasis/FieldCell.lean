import Canon.Lemmas.GeometricCanonicalBasis.FlagCell
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints

/-!
# Cells of flags over the spectrum of a field

The stable flags of a representation over a field are sorted into cells by the ways to distribute
the places of the vector spaces to the blocks of the flag. A flag in the cell of `p` lies in the
chart of `q` only when `p` has a lower height than `q`, or `p = q`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K : Type u} [Field K] {m n : ℕ} {μ : Fin m → ℕ}

/-- Over a field every flag lies in a cell. -/
theorem BundleFlag.exists_cell (V : BundleFlag n μ (Spec (.of K))) :
    ∃ (p : BlockPlacement (level (μ := μ)) (Fin n))
      (u : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(Spec (.of K), ⊤)),
      IsCellMatrix level p.equiv u ∧
        ∀ (t : Spec (.of K)) (r : Fin (m + 1)), V.sub t r = flagStep level
          (chartVector p.equiv (u.map ((Spec (.of K)).presheaf.germ ⊤ t trivial))) r := by
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨c, hc⟩ := V.exists_basis_global (t := t) fun U hU => opens_eq_top_of_mem K hU
  obtain ⟨c', hc'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of K)).hom.hom c
  obtain ⟨p, u, hu, hp⟩ := exists_blockPlacement level c'
  refine ⟨p, u.map (Scheme.ΓSpecIso (.of K)).inv.hom, hu.map _, fun s r => ?_⟩
  have h : (fun j => (Spec (.of K)).presheaf.germ ⊤ s trivial ∘ c j) =
      fun j => fieldToStalk K s ∘ c' j := by
    ext j a
    simp [hc', fieldToStalk]
  rw [hc, h, ← flagStep_comp, hp, flagStep_comp]
  rfl

/-- If a flag over a field lies in the cell of `p` and in the chart of `q`, then `p` has a lower
level than `q`, or they are equal. -/
theorem lt_or_eq_of_cell {p q : BlockPlacement (level (μ := μ)) (Fin n)} {t : Spec (.of K)}
    {u v : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(Spec (.of K), ⊤)}
    (hu : IsCellMatrix level p.equiv u) (hv : IsBlockUnipotent level v)
    (h : ∀ r : Fin (m + 1), flagStep level
      (chartVector p.equiv (u.map ((Spec (.of K)).presheaf.germ ⊤ t trivial))) r = flagStep level
      (chartVector q.equiv (v.map ((Spec (.of K)).presheaf.germ ⊤ t trivial))) r) :
    cellLevel level p.equiv < cellLevel level q.equiv ∨ p = q := by
  let φ : Γ(Spec (.of K), ⊤) →+* K := (Scheme.ΓSpecIso (.of K)).hom.hom
  refine lt_or_eq_of_blockPlacement (hu.map φ) (hv.map φ) fun r => ?_
  obtain ⟨b, hb⟩ := hu.isBlockUnipotent.exists_basis p.equiv
  obtain ⟨c, hc⟩ := hv.exists_basis q.equiv
  have hinj : Function.Injective ((Spec (.of K)).presheaf.germ ⊤ t trivial).hom := by
    have : IsDomain (CommRingCat.of K) := inferInstanceAs (IsDomain K)
    exact germ_injective_of_isIntegral _ (U := ⊤) t trivial
  have key (r : ℕ) : flagStep level (fun j => (Spec (.of K)).presheaf.germ ⊤ t trivial ∘ b j) r =
      flagStep level (fun j => (Spec (.of K)).presheaf.germ ⊤ t trivial ∘ c j) r := by
    rw [hb, hc]
    exact flagStep_eq_of_fin h r
  have := flagStep_eq_of_injective hinj b c key r
  rw [hb, hc] at this
  have e (w : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(Spec (.of K), ⊤))
      (σ : (Σ r, Fin (μ r)) ≃ Fin n) : flagStep level (chartVector σ (w.map φ)) r =
      Submodule.span K ((φ ∘ ·) '' (flagStep level (chartVector σ w) r : Set (Fin n → _))) :=
    (flagStep_comp φ level (chartVector σ w) r).symm
  rw [e, e, this]

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {ν : Fin m → I → ℕ}

variable (d ν) in
/-- The ways to distribute the places of `k ^ d i`, for every vertex `i`, to the blocks of a flag of
type `ν`. -/
abbrev FlagPlacement : Type u := ∀ i : I, BlockPlacement (level (μ := fun r => ν r i)) (Fin (d i))

/-- The bijections that belong to a distribution of the places. -/
noncomputable abbrev FlagPlacement.equiv (p : FlagPlacement d ν) (i : I) :
    (Σ r, Fin (ν r i)) ≃ Fin (d i) := (p i).equiv

/-- A block unipotent matrix of functions is determined by the flag that it describes. -/
theorem IsBlockUnipotent.eq_of_germ {n : ℕ} {μ : Fin m → ℕ} {T : Scheme.{u}}
    {σ : (Σ r, Fin (μ r)) ≃ Fin n} {u v : Matrix (Σ r, Fin (μ r)) (Σ r, Fin (μ r)) Γ(T, ⊤)}
    (hu : IsBlockUnipotent level u) (hv : IsBlockUnipotent level v)
    (h : ∀ (t : T) (r : Fin (m + 1)),
      flagStep level (chartVector σ (u.map (T.presheaf.germ ⊤ t trivial))) r =
        flagStep level (chartVector σ (v.map (T.presheaf.germ ⊤ t trivial))) r) : u = v := by
  ext p q
  refine section_ext fun t => ?_
  exact congrFun (congrFun ((hu.map (T.presheaf.germ ⊤ t trivial).hom).eq
    (hv.map (T.presheaf.germ ⊤ t trivial).hom) (flagStep_eq_of_fin (h t))) p) q

/-- Over a field every stable flag lies in a cell. -/
theorem IsStableFlag.exists_cell {x : Spec (.of K) ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) (Spec (.of K))} (h : IsStableFlag x V) :
    ∃ (p : FlagPlacement d ν) (c : ChartIndex out inn ν → Γ(Spec (.of K), ⊤)),
      IsChartPoint p.equiv c x V ∧ ∀ i, IsCellMatrix level (p.equiv i) (flagMatrix c i) := by
  choose p u hu hp using fun i => (V i).exists_cell
  obtain ⟨c, hc⟩ := h.exists_isChartPoint (σ := FlagPlacement.equiv p) fun i t =>
    ⟨_, (hu i).isBlockUnipotent.map _, hp i t⟩
  refine ⟨p, c, hc, fun i => ?_⟩
  rw [(isBlockUnipotent_flagMatrix c i).eq_of_germ (hu i).isBlockUnipotent fun t r =>
    (hc.sub i t r).symm.trans (hp i t r)]
  exact hu i

/-- The level of a distribution of the places: if a flag in the cell of `p` lies in the chart of
`q`, then `p` has a lower level than `q`, or they are equal. -/
noncomputable def FlagPlacement.height [Fintype I] (p : FlagPlacement d ν) : ℕ :=
  ∑ i, cellLevel level (p.equiv i)

/-- If a flag in the cell of `p` also lies in the chart of `q`, then `p` has a lower level than `q`,
or they are equal. -/
theorem IsChartPoint.height_lt_or_eq [Fintype I] {x : Spec (.of K) ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) (Spec (.of K))} {p q : FlagPlacement d ν}
    {b c : ChartIndex out inn ν → Γ(Spec (.of K), ⊤)} (h : IsChartPoint p.equiv c x V)
    (hc : ∀ i, IsCellMatrix level (p.equiv i) (flagMatrix c i)) (h' : IsChartPoint q.equiv b x V) :
    p.height < q.height ∨ p = q := by
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  have key (i : I) := lt_or_eq_of_cell (t := t) (hc i) (isBlockUnipotent_flagMatrix b i) fun r =>
    (h.sub i t r).symm.trans (h'.sub i t r)
  by_cases hpq : ∀ i, p i = q i
  · exact .inr (funext hpq)
  · push Not at hpq
    obtain ⟨i, hi⟩ := hpq
    refine .inl (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, (key i).resolve_right hi⟩)
    obtain h | h := key j
    · exact h.le
    · exact (congrArg (fun p : BlockPlacement level (Fin (d j)) => cellLevel level p.equiv) h).le

end ComparisonTheorems.GeometricCanonicalBasis
