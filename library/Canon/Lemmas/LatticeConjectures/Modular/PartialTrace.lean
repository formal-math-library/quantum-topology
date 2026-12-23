import Canon.Lemmas.LatticeConjectures.Modular.ChannelTrace
import Canon.Lemmas.LatticeConjectures.Modular.Rigid

/-!
# Closing a leg, and the loop that kills

A leg of an endomorphism is closed with the creation of a pair and its adjoint. On a splitting
channel `c` of `x a` this gives `d_c / d_x`, so a loop round a strand is the Hopf link value, and
with a nondegenerate braiding the weighted sum of the loops round any object is the projection to
its vacuum summands times `D²`.

## Main results

* `LatticeConjectures.closeLabel_channel`: closing a channel.
* `LatticeConjectures.ring_simpleObj`: a loop round a strand.
* `LatticeConjectures.sum_qdim_smul_ring`: the killing property on an arbitrary object.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The splittings of a product of two labels resolve its identity. -/
theorem sum_adjointHom_splitting_comp (a b : M) :
    ∑ c, ∑ i : T.V a b c, adjointHom (splitting i) ≫ splitting i =
      𝟙 (simpleObj T a ⊗ simpleObj T b) := by
  rw [← sum_coordinate_comp_component (simpleObj T a ⊗ simpleObj T b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (Fintype.sum_equiv (splittingEquiv a b c) _ _ fun ⟨⟨a', b'⟩, ⟨⟨⟨⟩, ha⟩, ⟨⟨⟩, hb⟩⟩, i⟩ => by
    obtain rfl : a' = a := ha
    obtain rfl : b' = b := hb
    rfl).symm

/-- The leg `a` of a morphism, closed by a loop on the right. -/
noncomputable def closeLabel {X Y : T.Obj} (a : M)
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) : X ⟶ Y :=
  (ρ_ X).inv ≫ (X ◁ labelCoevaluation a) ≫ (α_ _ _ _).inv ≫ (f ▷ simpleObj T (T.dual a)) ≫
    (α_ _ _ _).hom ≫ (Y ◁ adjointHom (labelCoevaluation a)) ≫ (ρ_ Y).hom

/-- Closing a leg is natural in the source. -/
theorem comp_closeLabel {X' X Y : T.Obj} (a : M) (g : X' ⟶ X)
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) :
    g ≫ closeLabel a f = closeLabel a ((g ▷ simpleObj T a) ≫ f) := by
  simp only [closeLabel, comp_whiskerRight, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- Closing a leg is natural in the target. -/
theorem closeLabel_comp {X Y Y' : T.Obj} (a : M) (g : Y ⟶ Y')
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) :
    closeLabel a f ≫ g = closeLabel a (f ≫ (g ▷ simpleObj T a)) := by
  simp only [closeLabel, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- Closing a leg is linear. -/
theorem closeLabel_sum_smul {ι : Type*} (S : Finset ι) {X Y : T.Obj} (a : M) (k : ι → ℂ)
    (f : ι → (X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a)) :
    closeLabel a (∑ i ∈ S, k i • f i) = ∑ i ∈ S, k i • closeLabel a (f i) := by
  simp only [closeLabel, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]

/-- The coefficient of a bent splitting is an entry of `bendRight`. -/
theorem splitting_comp_bend {x a c : M} (i : T.V x a c) (j : T.V c (T.dual a) x) :
    splitting j ≫ (splitting i ▷ simpleObj T (T.dual a)) ≫ (α_ _ _ _).hom ≫
        (simpleObj T x ◁ adjointHom (labelCoevaluation a)) ≫ (ρ_ (simpleObj T x)).hom =
      ((√(T.qdim a) : ℂ) * T.bendRight (T.cup a) x c i j) • 𝟙 (simpleObj T x) := by
  rw [← Category.assoc (splitting i ▷ _), ← Category.assoc,
    splitting_comp_associator x a (T.dual a) x ⟨c, i, j⟩, labelCoevaluation, adjointHom_smul,
    Complex.star_def, Complex.conj_ofReal]
  simp only [Preadditive.sum_comp, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Category.assoc, ← whiskerLeft_comp_assoc]
  rw [Finset.sum_eq_single ⟨T.one, T.unitL x, T.cup a⟩]
  · rw [FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul, whiskerLeft_id,
      splitting_unitL]
    erw [Category.id_comp, Iso.inv_hom_id]
    rw [smul_smul, mul_comm, mul_comm (√(T.qdim a) : ℂ)]
    rfl
  · rintro ⟨q, g, h⟩ - hne
    by_cases hq : q = T.one
    · subst hq
      obtain rfl := T.unitL_unique x g
      rw [FusionTheory.splitting_comp_adjointHom, if_neg fun e => hne (by subst e; rfl), zero_smul]
      simp
    · rw [hom_simpleObj_eq_zero hq (splitting h ≫ adjointHom (splitting (T.cup a)))]
      simp
  · simp

/-- A leg closed between two basis vectors of the channel `c` gives `d_c / d_x` times the
Kronecker delta. -/
theorem closeLabel_channel_pair {x a c : M} (i j : T.V x a c) :
    closeLabel a (adjointHom (splitting i) ≫ splitting j) =
      (if j = i then ((T.qdim c / T.qdim x : ℝ) : ℂ) else 0) • 𝟙 (simpleObj T x) := by
  let bend : T.V x a c → (simpleObj T c ⊗ simpleObj T (T.dual a) ⟶ simpleObj T x) := fun k =>
    (splitting k ▷ simpleObj T (T.dual a)) ≫ (α_ _ _ _).hom ≫
      (simpleObj T x ◁ adjointHom (labelCoevaluation a)) ≫ (ρ_ (simpleObj T x)).hom
  have hK : closeLabel a (adjointHom (splitting i) ≫ splitting j) =
      adjointHom (bend i) ≫ bend j := by
    simp only [bend, closeLabel, comp_whiskerRight, adjointHom_comp, adjointHom_whiskerRight,
      adjointHom_whiskerLeft, adjointHom_adjointHom, adjointHom_rightUnitor, Category.assoc]
    rw [show adjointHom (α_ (simpleObj T x) (simpleObj T a) (simpleObj T (T.dual a))).hom =
      (α_ _ _ _).inv from isUnitaryIso_associator _ _ _]
  have hd : ∀ k, bend k = ∑ l : T.V c (T.dual a) x,
      ((√(T.qdim a) : ℂ) * T.bendRight (T.cup a) x c k l) • adjointHom (splitting l) := by
    intro k
    conv_lhs => rw [← Category.id_comp (bend k), ← sum_adjointHom_splitting_comp c (T.dual a)]
    simp only [Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single x (fun c' _ hc' => Finset.sum_eq_zero fun l _ => by
      rw [hom_simpleObj_eq_zero hc' (splitting l ≫ bend k), Limits.comp_zero]) (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [splitting_comp_bend, Linear.comp_smul, Category.comp_id]
  rw [hK, hd, hd, adjointHom_sum]
  simp only [adjointHom_smul, adjointHom_adjointHom, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, FusionTheory.splitting_comp_adjointHom, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h := congrFun (congrFun (T.bendRight_mul_conjTranspose (T.cup a) x c) j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.star_def]
  calc _ = (T.qdim a : ℂ) * ∑ l, T.bendRight (T.cup a) x c j l *
        star (T.bendRight (T.cup a) x c i l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        nth_rw 3 [← Real.mul_self_sqrt (T.qdim_pos a).le]
        push_cast
        ring
    _ = _ := by
        rw [h]
        split_ifs with hji
        · rw [mul_one, ← Complex.ofReal_mul]
          have := T.qdim_pos a
          congr 1
          field_simp
        · simp

/-- A leg closed on the channel `c` gives `d_c / d_x`. -/
theorem closeLabel_channel {x a c : M} (i : T.V x a c) :
    closeLabel a (adjointHom (splitting i) ≫ splitting i) =
      ((T.qdim c / T.qdim x : ℝ) : ℂ) • 𝟙 (simpleObj T x) := by
  rw [closeLabel_channel_pair, if_pos rfl]

/-- A loop with label `a` round an object: the double exchange with the leg `a` closed. -/
noncomputable def ring (B : T.Braiding) (a : M) (Z : T.Obj) : Z ⟶ Z :=
  closeLabel a (exchange B.R Z (simpleObj T a) ≫ exchange B.R (simpleObj T a) Z)

/-- A loop round an object is natural in it. -/
theorem ring_natural (B : T.Braiding) (a : M) {X Y : T.Obj} (f : X ⟶ Y) :
    f ≫ ring B a Y = ring B a X ≫ f := by
  rw [ring, ring, comp_closeLabel, closeLabel_comp]
  congr 1
  have h1 : tensorMap f (𝟙 (simpleObj T a)) ≫ exchange B.R Y (simpleObj T a) =
      exchange B.R X (simpleObj T a) ≫ tensorMap (𝟙 _) f := exchange_natural_left B.R f _
  have h2 : tensorMap (𝟙 (simpleObj T a)) f ≫ exchange B.R (simpleObj T a) Y =
      exchange B.R (simpleObj T a) X ≫ tensorMap f (𝟙 _) := exchange_natural_right B.R _ f
  change tensorMap f (𝟙 (simpleObj T a)) ≫ _ = _ ≫ tensorMap f (𝟙 (simpleObj T a))
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- A loop round a strand is the normalised Hopf link value. -/
theorem ring_simpleObj (B : T.Braiding) (a x : M) :
    ring B a (simpleObj T x) = hopfChar B x a • 𝟙 (simpleObj T x) := by
  have h : exchange B.R (simpleObj T x) (simpleObj T a) ≫
        exchange B.R (simpleObj T a) (simpleObj T x) =
      ∑ p : Σ c, T.V x a c, monodromyPhase B x a p.1 •
        (adjointHom (splitting p.2) ≫ splitting p.2) := by
    refine (Category.id_comp _).symm.trans ?_
    erw [← sum_adjointHom_splitting_comp x a]
    simp only [Preadditive.sum_comp, Category.assoc, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    rw [splitting_comp_monodromy, Linear.comp_smul]
  rw [ring, h, closeLabel_sum_smul]
  simp only [closeLabel_channel, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [hopfChar, Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- The projection of an object onto its vacuum summands. -/
noncomputable def vacuumProjection (Z : T.Obj) : Z ⟶ Z :=
  ∑ x : Z.carrier T.one, coordinate x ≫ component x

/-- The killing property: the loops round an object, weighted by their dimensions, project it
onto its vacuum summands. -/
theorem sum_qdim_smul_ring (B : T.Braiding) (hB : B.IsNondegenerate) (Z : T.Obj) :
    ∑ a, (T.qdim a : ℂ) • ring B a Z =
      ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) • vacuumProjection Z := by
  refine hom_ext_component fun c z => ?_
  simp only [Preadditive.comp_sum, Linear.comp_smul, ring_natural, ring_simpleObj,
    Linear.smul_comp, Category.id_comp, smul_smul, ← Finset.sum_smul,
    sum_qdim_mul_hopfChar B hB, vacuumProjection]
  split_ifs with hc
  · subst hc
    rw [Finset.sum_eq_single z]
    · simp [← Category.assoc]
    · intro y _ hy
      simp [← Category.assoc, component_comp_coordinate, Ne.symm hy]
    · simp
  · have h0 : ∀ y : Z.carrier T.one, component z ≫ coordinate y ≫ component y = 0 := fun y => by
      rw [← Category.assoc, component_comp_coordinate_of_ne hc, Limits.zero_comp]
    simp [h0]

end LatticeConjectures
