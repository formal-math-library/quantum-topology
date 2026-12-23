import Canon.Lemmas.GeometricCanonicalBasis.BundleFlag
import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent

/-!
# Affine charts of partial flags of subbundles

A partial flag of type `μ` in the trivial bundle of rank `n` lies in the chart of a bijection `σ`
from `Σ r, Fin (μ r)` to `Fin n` at a point when its stalk is spanned by the columns of a block
unipotent matrix with rows placed by `σ`. The charts are open, they cover the base, and a flag that
lies in one of them everywhere comes from a single block unipotent matrix of functions.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

section Sections

variable {T : Scheme.{u}}

/-- Two global functions with the same germs are equal. -/
theorem section_ext {s s' : Γ(T, ⊤)}
    (h : ∀ t, T.presheaf.germ ⊤ t trivial s = T.presheaf.germ ⊤ t trivial s') : s = s' :=
  TopCat.Presheaf.section_ext T.sheaf ⊤ s s' fun t _ => h t

/-- A family of germs that is locally given by functions is given by a global function. -/
theorem exists_section_of_germ (g : ∀ t : T, T.presheaf.stalk t)
    (h : ∀ t, ∃ (U : T.Opens) (_ : t ∈ U) (s : Γ(T, U)),
      ∀ t' (ht' : t' ∈ U), T.presheaf.germ U t' ht' s = g t') :
    ∃ s : Γ(T, ⊤), ∀ t, T.presheaf.germ ⊤ t trivial s = g t := by
  choose U hU s hs using h
  obtain ⟨gl, hgl, -⟩ := T.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top)
    (fun t _ => Opens.mem_iSup.2 ⟨t, hU t⟩) s (by
      intro i j
      refine TopCat.Presheaf.section_ext T.sheaf _ _ _ fun t ht => ?_
      exact (TopCat.Presheaf.germ_res_apply T.presheaf _ t ht (s i)).trans
        ((hs i t ht.1).trans ((hs j t ht.2).symm.trans
          (TopCat.Presheaf.germ_res_apply T.presheaf _ t ht (s j)).symm)))
  refine ⟨gl, fun t => ?_⟩
  rw [← hs t t (hU t), ← hgl t]
  exact (TopCat.Presheaf.germ_res_apply T.presheaf _ t (hU t) gl).symm

end Sections

variable {m n : ℕ} {μ : Fin m → ℕ} {T T' : Scheme.{u}}

section Blocks

variable {R S : Type*} [CommRing R] [CommRing S] {J κ : Type*}

/-- The image of a step under a homomorphism of rings spans the step of the image of the basis. -/
theorem flagStep_comp (φ : R →+* S) (ρ : J → ℕ) (b : J → κ → R) (r : ℕ) :
    Submodule.span S ((φ ∘ ·) '' (flagStep ρ b r : Set (κ → R))) =
      flagStep ρ (fun j => φ ∘ b j) r := by
  rw [flagStep, span_comp_image_span, Set.image_image, flagStep]

/-- The steps from the number of blocks on are zero. -/
theorem flagStep_eq_bot (b : (Σ r : Fin m, Fin (μ r)) → κ → R) {r : ℕ} (hr : m ≤ r) :
    flagStep level b r = ⊥ := by
  have : {j : Σ r : Fin m, Fin (μ r) | r ≤ level j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj => absurd (hr.trans hj) (not_le.2 j.1.2)
  rw [flagStep, this, Set.image_empty, Submodule.span_empty]

/-- Flags agree at all steps as soon as they agree at the steps `0, …, m`. -/
theorem flagStep_eq_of_fin {b b' : (Σ r : Fin m, Fin (μ r)) → κ → R}
    (h : ∀ r : Fin (m + 1), flagStep level b r = flagStep level b' r) (r : ℕ) :
    flagStep level b r = flagStep level b' r := by
  by_cases hr : r < m + 1
  · exact h ⟨r, hr⟩
  · rw [flagStep_eq_bot b (by omega), flagStep_eq_bot b' (by omega)]

/-- The image of a block unipotent matrix under a homomorphism of rings is block unipotent. -/
theorem IsBlockUnipotent.map [DecidableEq J] {ρ : J → ℕ} {u : Matrix J J R}
    (hu : IsBlockUnipotent ρ u) (φ : R →+* S) : IsBlockUnipotent ρ (u.map φ) := by
  intro i j hij
  rw [Matrix.map_apply, hu i j hij, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The minor of an adapted basis on the blocks from `r` on, for the numbering `σ` of the
coordinates. -/
def stepMinor (b : (Σ r : Fin m, Fin (μ r)) → κ → R) (σ : (Σ r : Fin m, Fin (μ r)) ≃ κ) (r : ℕ) :
    Matrix {j : Σ r : Fin m, Fin (μ r) // r ≤ level j}
      {j : Σ r : Fin m, Fin (μ r) // r ≤ level j} R :=
  .of fun i j => b j (σ i)

/-- The determinants of the minors `stepMinor` are compatible with homomorphisms of rings. -/
theorem det_stepMinor_comp (φ : R →+* S) (b : (Σ r : Fin m, Fin (μ r)) → κ → R)
    (σ : (Σ r : Fin m, Fin (μ r)) ≃ κ) (r : ℕ) :
    (stepMinor (fun j => φ ∘ b j) σ r).det = φ (stepMinor b σ r).det :=
  (RingHom.map_det φ _).symm

end Blocks

namespace BundleFlag

variable {σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n}

/-- The flag `V` lies in the chart of `σ` at the point `t`. -/
def InChart (V : BundleFlag n μ T) (σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n) (t : T) : Prop :=
  ∃ u : Matrix (Σ r : Fin m, Fin (μ r)) (Σ r : Fin m, Fin (μ r)) (T.presheaf.stalk t),
    IsBlockUnipotent level u ∧
      ∀ r : Fin (m + 1), V.sub t r = flagStep level (chartVector σ u) r

/-- A flag lies in the chart of `σ` if and only if the minors of an adapted basis are invertible. -/
theorem inChart_iff (V : BundleFlag n μ T) {t : T}
    (b : Module.Basis (Σ r : Fin m, Fin (μ r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t))
    (hb : ∀ r : Fin (m + 1), V.sub t r = flagStep level b r) :
    V.InChart σ t ↔ ∀ r : ℕ, IsUnit (stepMinor b σ r).det := by
  simp_rw [← Matrix.isUnit_iff_isUnit_det]
  refine Iff.trans ?_ (exists_isBlockUnipotent_iff level σ b)
  exact exists_congr fun u => and_congr_right fun _ =>
    ⟨fun h => flagStep_eq_of_fin fun r => (hb r).symm.trans (h r), fun h r => (hb r).trans (h r)⟩

/-- At each point a flag lies in one of the charts. -/
theorem exists_inChart (V : BundleFlag n μ T) (t : T) : ∃ σ, V.InChart σ t := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  obtain ⟨σ, hσ⟩ := exists_equiv_isUnit level b
  exact ⟨σ, (V.inChart_iff b hb).2 fun r => (Matrix.isUnit_iff_isUnit_det _).1 (hσ r)⟩

/-- The pull-back of a flag along `f` lies in a chart at `t` exactly when the flag does at `f t`. -/
theorem inChart_pullback_iff (V : BundleFlag n μ T) (f : T' ⟶ T) {t : T'} :
    (V.pullback f).InChart σ t ↔ V.InChart σ (f t) := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk (f t)
  obtain ⟨b', hb'⟩ := exists_basis_comp (f.stalkMap t).hom b
  rw [V.inChart_iff b hb, (V.pullback f).inChart_iff b' fun r => ?_]
  · refine forall_congr' fun r => ?_
    rw [show (b' : _ → _) = fun j => (f.stalkMap t).hom ∘ b j from funext hb', det_stepMinor_comp]
    exact isUnit_map_iff (f.stalkMap t).hom _
  · change Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set (Fin n → _))) = _
    rw [hb r]
    refine (flagStep_comp (f.stalkMap t).hom level b r).trans ?_
    rw [show (b' : _ → _) = fun j => _ ∘ b j from funext hb']

/-- The chart of `σ` is open, and the block unipotent matrix of the flag exists near a point. -/
theorem InChart.exists_opens {V : BundleFlag n μ T} {t : T} (h : V.InChart σ t) :
    ∃ (U : T.Opens) (_ : t ∈ U)
      (u : Matrix (Σ r : Fin m, Fin (μ r)) (Σ r : Fin m, Fin (μ r)) Γ(T, U)),
      IsBlockUnipotent level u ∧ ∀ (s : T) (hs : s ∈ U) (r : Fin (m + 1)),
        V.sub s r = flagStep level (chartVector σ (u.map (T.presheaf.germ U s hs))) r := by
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
  let f : Γ(T, U) := ∏ r ∈ Finset.range m, (stepMinor b σ r).det
  have hf : t ∈ T.basicOpen f := by
    obtain ⟨b', hb'⟩ := exists_basis_comp (T.presheaf.germ U t hU).hom b
    have hb'' : (b' : _ → _) = fun j => (T.presheaf.germ U t hU).hom ∘ b j := funext hb'
    rw [V.inChart_iff b' fun r => by rw [hb t hU r, hb'']; rfl] at h
    rw [Scheme.mem_basicOpen _ _ _ hU, map_prod, IsUnit.prod_iff]
    intro r _
    have := h r
    rwa [hb'', det_stepMinor_comp] at this
  have hle : T.basicOpen f ≤ U := T.basicOpen_le f
  let φ : Γ(T, U) →+* Γ(T, T.basicOpen f) := (T.presheaf.map (homOfLE hle).op).hom
  have hφ : IsUnit (φ f) := RingedSpace.isUnit_res_basicOpen T.toRingedSpace f
  obtain ⟨b', hb'⟩ := exists_basis_comp φ b
  have hb'' : (b' : _ → _) = fun j => φ ∘ b j := funext hb'
  have hM (r : ℕ) : IsUnit (stepMinor b' σ r) := by
    by_cases hr : r < m
    · rw [Matrix.isUnit_iff_isUnit_det, hb'', det_stepMinor_comp]
      rw [map_prod, IsUnit.prod_iff] at hφ
      exact hφ r (Finset.mem_range.2 hr)
    · have : IsEmpty {j : Σ r : Fin m, Fin (μ r) // r ≤ level j} :=
        ⟨fun j => hr (j.2.trans_lt j.1.1.2)⟩
      exact isUnit_of_subsingleton _
  obtain ⟨u, hu, hub⟩ := (exists_isBlockUnipotent_iff level σ b').2 hM
  refine ⟨T.basicOpen f, hf, u, hu, fun s hs r => ?_⟩
  have key := congrArg (fun W : Submodule _ _ => Submodule.span (T.presheaf.stalk s)
    (((T.presheaf.germ _ s hs).hom ∘ ·) '' (W : Set (Fin n → Γ(T, T.basicOpen f))))) (hub r)
  refine Eq.trans ?_ (key.trans (flagStep_comp (T.presheaf.germ _ s hs).hom level _ r))
  refine Eq.trans ?_ (flagStep_comp (T.presheaf.germ _ s hs).hom level b' r).symm
  rw [hb s (hle hs) r, hb'', flagStep]
  congr 2
  ext j a
  exact (TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE hle) s hs (b j a)).symm

/-- A flag that lies in the chart everywhere is given by one global block unipotent matrix. -/
theorem exists_isBlockUnipotent {V : BundleFlag n μ T} (h : ∀ t, V.InChart σ t) :
    ∃ u : Matrix (Σ r : Fin m, Fin (μ r)) (Σ r : Fin m, Fin (μ r)) Γ(T, ⊤),
      IsBlockUnipotent level u ∧ ∀ (t : T) (r : Fin (m + 1)), V.sub t r =
        flagStep level (chartVector σ (u.map (T.presheaf.germ ⊤ t trivial))) r := by
  choose u hu hV using h
  have loc (i j) : ∃ s : Γ(T, ⊤), ∀ t, T.presheaf.germ ⊤ t trivial s = u t i j := by
    refine exists_section_of_germ (fun t => u t i j) fun t => ?_
    obtain ⟨U, hU, w, hw, hVw⟩ := InChart.exists_opens ⟨u t, hu t, hV t⟩
    refine ⟨U, hU, w i j, fun t' ht' => ?_⟩
    have := (hw.map (T.presheaf.germ U t' ht').hom).eq (hu t') (σ := σ)
      (flagStep_eq_of_fin fun r => (hVw t' ht' r).symm.trans (hV t' r))
    exact congrFun (congrFun this i) j
  choose v hv using loc
  have hv' (t : T) : (Matrix.of v).map (T.presheaf.germ ⊤ t trivial) = u t := by
    ext i j
    exact hv i j t
  refine ⟨.of v, fun i j hij => section_ext fun t => ?_, fun t r => by rw [hv', hV]⟩
  rw [Matrix.of_apply, hv, hu t i j hij, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end BundleFlag

end ComparisonTheorems.GeometricCanonicalBasis
