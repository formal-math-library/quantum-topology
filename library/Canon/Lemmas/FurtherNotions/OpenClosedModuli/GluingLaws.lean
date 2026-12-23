/-
Coordinates of the isomorphisms of determinant lines for glued surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.AnnulusBases
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Products

/-!
# The isomorphisms for glued surfaces in coordinates

## Main results

* `FurtherNotions.OpenClosedModuli.tmul_assoc`, `pull_tmul`: composites of three surfaces, and maps.
* `FurtherNotions.OpenClosedModuli.apply_tmul_swap`: the exchange of the parts of a disjoint union.
* `FurtherNotions.OpenClosedModuli.tmul_interchange`: disjoint unions of composites.
* `FurtherNotions.OpenClosedModuli.tmul_unit`, `unit_tmul`: surfaces of width zero are units.
* `FurtherNotions.OpenClosedModuli.exists_bases_annulus`, `eq_symm_power_of_apply_eq_one`: annuli of
  width zero.
-/

open AlgebraicTopology CategoryTheory ChainFactorization DetCohomology Function Module Set
  StatementNotions.OpenModuli TensorProduct PairOrientation

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d : ℤ} {α α' β β' γ γ' : OpenClosedBoundary L} {m n : ℕ}

section Composites

variable {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n} {V : OpenClosedFamily α γ n}
  {i : ExtendedSimplex n → X.carrier → V.carrier} {j : ExtendedSimplex n → Y.carrier → V.carrier}
  {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
    surfaceLine K d V.outgoingPart}

/-- The isomorphism for a composite in coordinates that belong to glued orientations. -/
theorem endEquiv_tmul (h : OpenClosedFamily.IsComposite X Y V i j) (hφ : IsGluing h φ)
    {o : PairOrientation (outgoingEnds X)} {o' : PairOrientation (outgoingEnds Y)}
    {o'' : PairOrientation (outgoingEnds V)}
    (H : IsGlued (totalMap h.left.1.1) (totalMap h.right.1.1) o o' o'')
    {x : surfaceLine K d X.outgoingPart} {y : surfaceLine K d Y.outgoingPart} {r r' : K}
    (hr : endEquiv X x = r • o.power K d) (hr' : endEquiv Y y = r' • o'.power K d) :
    endEquiv V (φ (y ⊗ₜ x)) = (r' * r) • o''.power K d :=
  IsProductIso.endEquiv_eq hφ (isPairGluing_composite h) H hr hr'

/-- The two ways to glue three surfaces give the same isomorphism. -/
theorem tmul_assoc {δ : OpenClosedBoundary L} {Z : OpenClosedFamily γ δ n}
    {W : OpenClosedFamily β δ n} {T : OpenClosedFamily α δ n}
    {k : ExtendedSimplex n → V.carrier → T.carrier} {l : ExtendedSimplex n → Z.carrier → T.carrier}
    {p : ExtendedSimplex n → Y.carrier → W.carrier} {q : ExtendedSimplex n → Z.carrier → W.carrier}
    {r : ExtendedSimplex n → W.carrier → T.carrier} (h : OpenClosedFamily.IsComposite X Y V i j)
    (hT : OpenClosedFamily.IsComposite V Z T k l) (hW : OpenClosedFamily.IsComposite Y Z W p q)
    (hr : OpenClosedFamily.IsComposite X W T (fun b => k b ∘ i b) r)
    (e₁ : ∀ b y, r b (p b y) = k b (j b y)) (e₂ : ∀ b z, r b (q b z) = l b z)
    (hφ : IsGluing h φ)
    {φ' : surfaceLine K d Z.outgoingPart ⊗[K] surfaceLine K d V.outgoingPart ≃ₗ[K]
      surfaceLine K d T.outgoingPart} (hφ' : IsGluing hT φ')
    {ψ : surfaceLine K d Z.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d W.outgoingPart} (hψ : IsGluing hW ψ)
    {ψ' : surfaceLine K d W.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d T.outgoingPart} (hψ' : IsGluing hr ψ') (x y z) :
    φ' (z ⊗ₜ φ (y ⊗ₜ x)) = ψ' (ψ (z ⊗ₜ y) ⊗ₜ x) := by
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have c := (nonempty_orientation Z).some
  have hv := ((isPairGluing_composite h).exists_isGlued a b).choose_spec
  have ht := ((isPairGluing_composite hT).exists_isGlued
    ((isPairGluing_composite h).exists_isGlued a b).choose c).choose_spec
  have hw := ((isPairGluing_composite hW).exists_isGlued b c).choose_spec
  have hx := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hy := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  have hz := (exists_eq_smul_power (endEquiv Z z) c).choose_spec
  exact (endEquiv T).injective ((endEquiv_tmul hT hφ' ht (endEquiv_tmul h hφ hv hx hy) hz).trans
    (Eq.trans (congrArg (· • _) (mul_assoc _ _ _).symm) (endEquiv_tmul hr hψ'
      ((isPairGluing_composite h).isGlued_assoc (isPairGluing_composite hT)
        (isPairGluing_composite hW) (isPairGluing_composite hr)
          (fun q => Prod.ext rfl (e₁ q.1 q.2)) (fun q => Prod.ext rfl (e₂ q.1 q.2)) hv ht hw) hx
            (endEquiv_tmul hW hψ hw hy hz)).symm))

/-- A unit changes an isomorphism with a free module of rank one, unless it is `1`. -/
theorem trans_smulOfUnit_eq_iff {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M ≃ₗ[K] N) (e : N ≃ₗ[K] K) (r : Kˣ) :
    φ.trans (LinearEquiv.smulOfUnit r) = φ ↔ r = 1 := by
  refine ⟨fun h => Units.ext ?_, fun h => LinearEquiv.ext fun x => h ▸ one_smul K (φ x)⟩
  have h₁ : r • φ (φ.symm (e.symm 1)) = φ (φ.symm (e.symm 1)) := LinearEquiv.congr_fun h _
  rw [φ.apply_symm_apply] at h₁
  simpa [Units.smul_def] using congrArg e h₁

end Composites

section Unions

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily γ γ' n}

/-- The sign of the exchange of two oriented pieces in the powers of the determinant lines. -/
theorem power_ite {S : Type} [TopologicalSpace S] {A : Set S} (o : PairOrientation A) (a b : ℤ) :
    PairOrientation.power K d (if Even (a * b) then o else -o) =
      (((d * a * (d * b)).negOnePow : ℤ) : K) • o.power K d := by
  split_ifs with h
  · rw [Int.negOnePow_even _ (by
      rw [show d * a * (d * b) = d * d * (a * b) by ring]
      exact h.mul_left _), Units.val_one, Int.cast_one, one_smul]
  · have : (d * a * (d * b)).negOnePow = d.negOnePow := by
      rw [Int.negOnePow_eq_iff, show d * a * (d * b) - d = d * (d * (a * b) - 1) by ring]
      rcases Int.even_or_odd d with hd | hd
      · exact hd.mul_right _
      · exact ((hd.mul (Int.not_even_iff_odd.1 h)).sub_odd odd_one).mul_left _
    rw [PairOrientation.power_neg, this]

/-- Elements with proportional images are proportional. -/
theorem eq_smul_of_apply_eq {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (e : M ≃ₗ[K] N) {v w : M} {c c' : N} {r r' k : K} (hv : e v = r • c)
    (hw : e w = r' • c') (hr : r' = r) (hc : c' = k • c) : w = k • v :=
  e.injective (by rw [hw, hr, hc, map_smul, hv, smul_comm])

/-- The isomorphisms for the two orders of disjoint pieces. -/
theorem apply_tmul_swap {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
    {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}
    (P : IsPairGluing (outgoingEnds Y) (outgoingEnds X) (outgoingEnds Z) g f)
    (Q : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g)
    {φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} (hφ : IsProductIso g f φ)
    {ψ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} (hψ : IsProductIso f g ψ) (x y) :
    ψ (y ⊗ₜ x) = (((d * X.degree * (d * Y.degree)).negOnePow : ℤ) : K) • φ (x ⊗ₜ y) := by
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have H := (P.exists_isGlued b a).choose_spec
  have hx := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hy := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  exact eq_smul_of_apply_eq (endEquiv Z) (hφ.endEquiv_eq P H hy hx)
    (hψ.endEquiv_eq Q (P.isGlued_swap Q H) hx hy) (mul_comm _ _) ((power_ite _ _ _).trans (by
      rw [← degree_eq_eulerChar, ← degree_eq_eulerChar, mul_comm (d * _)]))

/-- The isomorphisms for the disjoint union of two composites and for the composite of two disjoint
unions. -/
theorem tmul_interchange {α'' β'' : OpenClosedBoundary L} {X' : OpenClosedFamily α' α'' n}
    {Y' : OpenClosedFamily β' β'' n} {Z : OpenClosedFamily (α.union β) (α'.union β') n}
    {Z' : OpenClosedFamily (α'.union β') (α''.union β'') n}
    {T : OpenClosedFamily (α.union β) (α''.union β'') n} {V : OpenClosedFamily α α'' n}
    {W : OpenClosedFamily β β'' n} {i j i' j' k k' p p' q q' r s}
    (h : OpenClosedFamily.IsUnion X Y Z i j) (h' : OpenClosedFamily.IsUnion X' Y' Z' i' j')
    (hT : OpenClosedFamily.IsComposite Z Z' T k k') (hV : OpenClosedFamily.IsComposite X X' V p p')
    (hW : OpenClosedFamily.IsComposite Y Y' W q q') (hu : OpenClosedFamily.IsUnion V W T r s)
    (e₁ : ∀ b x, r b (p b x) = k b (i b x)) (e₂ : ∀ b x, r b (p' b x) = k' b (i' b x))
    (e₃ : ∀ b y, s b (q b y) = k b (j b y)) (e₄ : ∀ b y, s b (q' b y) = k' b (j' b y))
    {φ φ' χ χ' ψ ψ'} (hφ : IsUnionIso (K := K) (d := d) h φ) (hφ' : IsUnionIso h' φ')
    (hχ : IsGluing hT χ) (hψ : IsGluing hV ψ) (hψ' : IsGluing hW ψ') (hχ' : IsUnionIso hu χ')
    (x y x' y') : χ' (ψ (x' ⊗ₜ x) ⊗ₜ ψ' (y' ⊗ₜ y)) =
      (((d * Y'.degree * (d * X.degree)).negOnePow : ℤ) : K) •
        χ (φ' (x' ⊗ₜ y') ⊗ₜ φ (x ⊗ₜ y)) := by
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have a' := (nonempty_orientation X').some
  have b' := (nonempty_orientation Y').some
  have H := (isPairGluing_union h).exists_isGlued b a
  have H' := (isPairGluing_union h').exists_isGlued b' a'
  have HT := ((isPairGluing_composite hT).exists_isGlued H.choose H'.choose).choose_spec
  have HV := ((isPairGluing_composite hV).exists_isGlued a a').choose_spec
  have HW := ((isPairGluing_composite hW).exists_isGlued b b').choose_spec
  have hx := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hy := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  have hx' := (exists_eq_smul_power (endEquiv X' x') a').choose_spec
  have hy' := (exists_eq_smul_power (endEquiv Y' y') b').choose_spec
  have key := (isPairGluing_composite hT).isGlued_interchange (isPairGluing_union h)
    (isPairGluing_union h') (isPairGluing_union hu) (isPairGluing_composite hW)
    (isPairGluing_composite hV) (fun q => Prod.ext rfl (e₁ q.1 q.2))
    (fun q => Prod.ext rfl (e₂ q.1 q.2)) (fun q => Prod.ext rfl (e₃ q.1 q.2))
    (fun q => Prod.ext rfl (e₄ q.1 q.2)) HT H.choose_spec H'.choose_spec HW HV
  exact eq_smul_of_apply_eq (endEquiv T)
    (endEquiv_tmul hT hχ HT
      (IsProductIso.endEquiv_eq hφ (isPairGluing_union h) H.choose_spec hy hx)
      (IsProductIso.endEquiv_eq hφ' (isPairGluing_union h') H'.choose_spec hy' hx'))
    (IsProductIso.endEquiv_eq hχ' (isPairGluing_union hu) key (endEquiv_tmul hW hψ' HW hy hy')
      (endEquiv_tmul hV hψ HV hx hx')) (mul_mul_mul_comm _ _ _ _) ((power_ite _ _ _).trans (by
        rw [← degree_eq_eulerChar, ← degree_eq_eulerChar]))

end Unions

section Units

variable {S : OpenClosedFamily α α n} {o : PairOrientation (outgoingEnds S)}

/-- A map that does not move points is a quasi-isomorphism. -/
theorem isQuis_relRestrict_of_eq {X : OpenClosedFamily β γ n}
    {f : C(ExtendedSimplex n × X.carrier, _)} (hf : ∀ q, f q = q)
    {h : MapsTo f (outgoingEnds X) (outgoingEnds X)} : (relRestrict f h).IsQuis := by
  obtain rfl : f = .id _ := ContinuousMap.ext hf
  exact IsPairIso.isQuis (f := .id _) ⟨.id, surjective_id, fun _ => .rfl⟩

/-- Surfaces of width zero at the incoming boundaries. -/
theorem tmul_unit (ho : o.IsOne) {X : OpenClosedFamily α β n}
    {i : ExtendedSimplex n → S.carrier → X.carrier}
    (h : OpenClosedFamily.IsComposite S X X i fun _ => id)
    {φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d S.outgoingPart ≃ₗ[K]
      surfaceLine K d X.outgoingPart} (hφ : IsGluing h φ) (t) :
    φ (t ⊗ₜ (endEquiv S).symm (o.power K d)) = t := by
  have b := (nonempty_orientation X).some
  have hb := (exists_eq_smul_power (endEquiv X t) b).choose_spec
  have H := ((isPairGluing_composite h).isGlued_one_left_iff ho
    (isQuis_relRestrict_of_eq fun _ => rfl)).2 (isPullback_of_eq_id (fun _ => rfl) b)
  exact (endEquiv X).injective ((endEquiv_tmul h hφ H
    (((endEquiv S).apply_symm_apply _).trans (one_smul K _).symm) hb).trans
      ((congrArg (· • _) (mul_one _)).trans hb.symm))

/-- Surfaces of width zero at the outgoing boundaries. -/
theorem unit_tmul (ho : o.IsOne) {X : OpenClosedFamily β α n}
    {i : ExtendedSimplex n → S.carrier → X.carrier}
    (h : OpenClosedFamily.IsComposite X S X (fun _ => id) i)
    {φ : surfaceLine K d S.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d X.outgoingPart} (hφ : IsGluing h φ) (t) :
    φ ((endEquiv S).symm (o.power K d) ⊗ₜ t) = t := by
  have b := (nonempty_orientation X).some
  have hb := (exists_eq_smul_power (endEquiv X t) b).choose_spec
  have H := ((isPairGluing_composite h).isGlued_one_right_iff ho (hi := fun _ hq => hq)
    (isQuis_relRestrict_of_eq fun _ => rfl)).2 (isPullback_of_eq_id (fun _ => rfl) b)
  exact (endEquiv X).injective ((endEquiv_tmul h hφ H hb
    (((endEquiv S).apply_symm_apply _).trans (one_smul K _).symm)).trans
      ((congrArg (· • _) (one_mul _)).trans hb.symm))

end Units

section Pullback

variable {X : OpenClosedFamily α α' n} {X' : OpenClosedFamily α α' m}

/-- The pullback of a section in coordinates. -/
theorem endEquiv_pull (u : X'.simplex ⟶ X.simplex) {x : surfaceLine K d X.outgoingPart}
    {o : PairOrientation (outgoingEnds X)} {r : K} (h : endEquiv X x = r • o.power K d) :
    endEquiv X' (surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total u) x) =
      r • PairOrientation.power K d
        (o.pull (ModuliSimplex.total u) (mapsTo_outgoingEnds u) (bijective_total u)) :=
  (isEndRelative_iff.1 ((isEndRelative_iff.2 h).pull u)).trans
    (PairOrientation.pull_smul_power (bijective_total u) rfl)

/-- The isomorphisms for two glued surfaces commute with maps between them. -/
theorem pull_tmul {Y : OpenClosedFamily β β' n} {Y' : OpenClosedFamily β β' m}
    {Z : OpenClosedFamily γ γ' n} {Z' : OpenClosedFamily γ γ' m}
    {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
    {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}
    {f' : C(ExtendedSimplex m × X'.carrier, ExtendedSimplex m × Z'.carrier)}
    {g' : C(ExtendedSimplex m × Y'.carrier, ExtendedSimplex m × Z'.carrier)}
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    {φ' : surfaceLine K d Y'.outgoingPart ⊗[K] surfaceLine K d X'.outgoingPart ≃ₗ[K]
      surfaceLine K d Z'.outgoingPart}
    (h : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g)
    (h' : IsPairGluing (outgoingEnds X') (outgoingEnds Y') (outgoingEnds Z') f' g')
    (hφ : IsProductIso f g φ) (hφ' : IsProductIso f' g' φ') (u : X'.simplex ⟶ X.simplex)
    (v : Y'.simplex ⟶ Y.simplex) (w : Z'.simplex ⟶ Z.simplex)
    (hu : ∀ q, ModuliSimplex.total w (f' q) = f (ModuliSimplex.total u q))
    (hv : ∀ q, ModuliSimplex.total w (g' q) = g (ModuliSimplex.total v q)) (x y) :
    surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total w) (φ (y ⊗ₜ x)) =
      φ' (surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total v) y ⊗ₜ
        surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total u) x) := by
  have a := (nonempty_orientation X).some
  have b := (nonempty_orientation Y).some
  have H := (h.exists_isGlued a b).choose_spec
  have ha := (exists_eq_smul_power (endEquiv X x) a).choose_spec
  have hb := (exists_eq_smul_power (endEquiv Y y) b).choose_spec
  exact (endEquiv Z').injective ((endEquiv_pull w (hφ.endEquiv_eq h H ha hb)).trans
    (hφ'.endEquiv_eq h' (h.isGlued_of_isPullback h' hu hv ⟨_, bijective_total u, rfl⟩
      ⟨_, bijective_total v, rfl⟩ ⟨_, bijective_total w, rfl⟩ H) (endEquiv_pull u ha)
        (endEquiv_pull v hb)).symm)

end Pullback

section Annuli

variable {X : OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
  ⟨1, 0, Fin.elim0, Fin.elim0⟩ n}

/-- Annuli have no outgoing open boundaries. -/
theorem outgoingPart_eq_empty : X.outgoingPart = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim0

/-- The outgoing collar of an annulus of width zero is the annulus. -/
theorem surjective_circleMap (hX : ∀ b, Surjective (X.outgoing (.inl 0) b)) :
    Surjective (circleMap X) := fun q =>
  (hX q.1 q.2).elim fun z h => ⟨⟨(0 : Fin 1), q.1, z⟩, Prod.ext rfl h⟩

/-- The unit class generates the cohomology of degree `0`. -/
theorem exists_basis_unitClass (hX : ∀ b, Surjective (X.outgoing (.inl 0) b)) :
    ∃ x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0),
      x 0 = relativeCohomology.unitClass ℤ rfl := by
  have hc : IsPairIso (∅ : Set (ExtendedSimplex n × collar (.inl 0 : Fin 1 ⊕ Fin 0)))
      (∅ : Set (ExtendedSimplex n × X.carrier)) (totalMap (X.isCollar_outgoing (.inl 0)).1) :=
    ⟨isOpenEmbedding_totalMap _, fun q => (hX q.1 q.2).elim fun z h => ⟨(q.1, z), Prod.ext rfl h⟩,
      fun _ => .rfl⟩
  obtain ⟨f, hf⟩ := exists_collarValue (β := (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L))
    (n := n) 0
  let e := (LinearEquiv.ofBijective _ (hc.bijective 0 two_pos)).trans f
  refine ⟨(Basis.singleton (Fin 1) ℤ).map e.symm, (Basis.map_apply _ _ _).trans
    (e.symm_apply_eq.2 (Eq.trans ?_ ((hf (relativeCohomology.unitClass ℤ rfl) 1).1
      (one_smul ℤ _).symm).symm))⟩
  simp

/-- The generator of the cohomology of degree `1` that corresponds to one of degree `0`. -/
theorem exists_basis_areDual (hX : ∀ b, Surjective (X.outgoing (.inl 0) b))
    (x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0)) :
    ∃ z : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1),
      AreDual (relativeCohomology.map ℤ ℤ 0 (circleMap X) (mapsTo_empty _ _) (x 0))
        (relativeCohomology.map ℤ ℤ 1 (circleMap X) (mapsTo_empty _ _) (z 0)) := by
  have hi : IsPairIso (∅ : Set (Σ k, ClosedCollar _ n k)) (∅ : Set (ExtendedSimplex n × X.carrier))
    (circleMap X) := ⟨isOpenEmbedding_circleMap X, surjective_circleMap hX, fun _ => .rfl⟩
  obtain ⟨D, hD, -⟩ := exists_dualEquiv (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L) n
  let e := LinearEquiv.ofBijective _ (hi.bijective 0 two_pos)
  let f := LinearEquiv.ofBijective _ (hi.bijective 1 one_lt_two)
  refine ⟨x.map ((e.trans D).trans f.symm), (hD _ _).2 ?_⟩
  rw [Basis.map_apply]
  exact (f.apply_symm_apply _).symm

/-- Generators of the cohomology of an annulus of width zero that correspond to each other. -/
theorem exists_bases_annulus (hX : ∀ b, Surjective (X.outgoing (.inl 0) b)) :
    ∃ (x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0))
      (_ : Basis (Fin 0) ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0))
      (z : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1)),
      x 0 = relativeCohomology.unitClass ℤ rfl ∧
        AreDual (relativeCohomology.map ℤ ℤ 0 (circleMap X) (mapsTo_empty _ _) (x 0))
          (relativeCohomology.map ℤ ℤ 1 (circleMap X) (mapsTo_empty _ _) (z 0)) := by
  obtain ⟨x, hx⟩ := exists_basis_unitClass hX
  obtain ⟨z, hz⟩ := exists_basis_areDual hX x
  obtain ⟨-, y, -, -⟩ := exists_isOne (A := (∅ : Set X.outgoingPart)) fun q =>
    (outgoingPart_eq_empty ▸ q.2 : q.1 ∈ (∅ : Set (ExtendedSimplex n × X.carrier)))
  exact ⟨x, y, z, hx, hz⟩

/-- The class that corresponds to the unit class has the value `1` on the outgoing circle. -/
theorem evalLoop_eq_one {x : relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0}
    {z : relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1}
    (hx : x = relativeCohomology.unitClass ℤ rfl)
    (h : AreDual (relativeCohomology.map ℤ ℤ 0 (circleMap X) (mapsTo_empty _ _) x)
      (relativeCohomology.map ℤ ℤ 1 (circleMap X) (mapsTo_empty _ _) z))
    {b : ExtendedSimplex n} {q : ExtendedSimplex n × X.carrier} {c : Path q q}
    (hc : ∀ t : unitInterval, ∃ w, w.1.1 = !₂[9 + 4 * Real.sin (2 * Real.pi * t),
      4 * Real.cos (2 * Real.pi * t)] ∧ c t = (b, X.outgoing (.inl 0) b w)) :
    relativeCohomology.evalLoop ℤ ℤ ∅ c z = 1 := by
  subst hx
  have h₁ := (existsUnique_smul_unitClass (L := L) (β := ⟨1, 0, Fin.elim0, Fin.elim0⟩) 0 _).unique
    (h (0 : Fin 1) b) (one_smul ℤ (relativeCohomology.unitClass ℤ rfl)).symm
  refine Eq.trans ?_ h₁
  refine Eq.trans ?_ (relativeCohomology.evalLoop_map _ _ _ _).symm
  refine Eq.trans ?_ (relativeCohomology.evalLoop_map _ _ _ _).symm
  refine LinearMap.congr_fun (evalLoop_congr fun t => ?_) z
  obtain ⟨w, hw, ht⟩ := hc t
  exact ht.trans (congrArg (fun w => (b, X.outgoing (.inl 0) b w)) (Subtype.ext (Subtype.ext hw)))

/-- The sign of a product is trivial, if the first surface has no cohomology. -/
theorem eq_sign_smul_mul {a b c : K} (h : a = b) (hc : c = 1) :
    a = (d * ((0 : ℕ) * ((1 : ℕ) + (1 : ℕ)))).negOnePow • (c * b) := by
  rw [h, hc, one_mul, Nat.cast_zero, zero_mul, mul_zero, Int.negOnePow_zero, one_smul]

/-- The line of an annulus of width zero in terms of corresponding generators. -/
theorem exists_isEndRelative_of_surjective (hX : ∀ b, Surjective (X.outgoing (.inl 0) b))
    (x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0))
    (y : Basis (Fin 0) ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0))
    (z : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1))
    (h : AreDual (relativeCohomology.map ℤ ℤ 0 (circleMap X) (mapsTo_empty _ _) (x 0))
      (relativeCohomology.map ℤ ℤ 1 (circleMap X) (mapsTo_empty _ _) (z 0)))
    (s : surfaceLine K d X.outgoingPart) : ∃ t, IsEndRelative X s t ∧
      ∃ a b, t.1 0 0 a b = s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z := by
  obtain ⟨-, x₀, x₁, -⟩ := exists_isOne (A := outgoingEnds X) fun q =>
    (hX q.1 q.2).elim fun w h => ⟨_, w, h⟩
  have H := exists_isAdapted_of_surjective (K := K) (d := d)
    outgoingPart_eq_empty (isOpenEmbedding_circleMap X) (surjective_circleMap hX) x₀ x₁ x y z s
  obtain ⟨t, u, r, y₀, y₁, z₀, z₁, ht, hr, hu, hz, h₀, h₁, H⟩ := H
  refine ⟨t, ⟨r, u, 1, y₀, y₁, hr, fun i => ?_, hu, 0, 1, 0, 0, 1, x₀, x₁, y₀, y₁, z₀, z₁, H, ?_⟩,
    x₀, x₁, ht⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h₀ ▸ h₁ ▸ h
  · exact eq_sign_smul_mul hz hu

/-- The section with the coordinate `1` at corresponding generators is the unit. -/
theorem eq_symm_power_of_apply_eq_one (hX : ∀ b, Surjective (X.outgoing (.inl 0) b))
    {x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0)}
    {y : Basis (Fin 0) ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0)}
    {z : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1)}
    (h : AreDual (relativeCohomology.map ℤ ℤ 0 (circleMap X) (mapsTo_empty _ _) (x 0))
      (relativeCohomology.map ℤ ℤ 1 (circleMap X) (mapsTo_empty _ _) (z 0)))
    {s : surfaceLine K d X.outgoingPart} (hs : s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z = 1)
    {o : PairOrientation (outgoingEnds X)} (ho : o.IsOne) :
    s = (endEquiv X).symm (o.power K d) := by
  obtain ⟨t, ht, a, b, H⟩ := exists_isEndRelative_of_surjective hX x y z h s
  exact (LinearEquiv.eq_symm_apply _).2 ((isEndRelative_iff.1 ht).trans
    ((eq_power_of_isOne ho (H.trans hs)).trans (one_smul K _)))

end Annuli

end FurtherNotions.OpenClosedModuli
