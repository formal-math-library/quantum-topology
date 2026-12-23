/-
Maps of homotopy colimits that are quasi-isomorphisms.
-/
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Acyclic
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Functoriality

/-!
# Homotopy invariance of homotopy colimits

A map of diagrams that is surjective with acyclic kernels at each object gives a quasi-isomorphism
of the homotopy colimits.

## Main results

* `FurtherNotions.HomotopyColimit.quasiIso_objectMap`.
-/

open CategoryTheory Limits ChainFactorization FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.HomotopyColimit

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]

/-- A surjective chain map with acyclic kernel is a quasi-isomorphism. -/
theorem quasiIso_of_surjective {X Y : ChainComplex (ModuleCat.{w} K) ℕ} (f : X ⟶ Y)
    (hf : ∀ n, Function.Surjective (f.f n))
    (h : ∀ n x, X.d n (n - 1) x = 0 → f.f n x = 0 → ∃ y, X.d (n + 1) n y = x ∧ f.f (n + 1) y = 0) :
    QuasiIso f := by
  have comm (i j) (w : X.X i) : Y.d i j (f.f i w) = f.f j (X.d i j w) := congr($(f.comm i j) w)
  have dd (i j l) (w : X.X i) : X.d j l (X.d i j w) = 0 := congr($(X.d_comp_d i j l) w)
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff f (n + 1) n (n - 1) (by simp)
    (by cases n <;> simp)]
  refine ⟨fun z hz => ?_, fun x b hx hb => ?_⟩
  · obtain ⟨v, hv⟩ := hf n z
    rcases n with _ | n
    · exact ⟨v, 0, by simp, by rw [map_zero, add_zero]; exact hv.symm⟩
    · obtain ⟨y, hy, hfy⟩ := h n (X.d (n + 1) n v) (dd _ _ _ v) (by rw [← comm, hv]; exact hz)
      refine ⟨v - y, 0, ?_, ?_⟩
      · change X.d (n + 1) n (v - y) = 0
        rw [map_sub, hy, sub_self]
      · rw [map_sub, hv, hfy, sub_zero, map_zero, add_zero]
  · obtain ⟨v, hv⟩ := hf (n + 1) b
    obtain ⟨y, hy, -⟩ := h n (x - X.d (n + 1) n v) (by rw [map_sub, hx, dd, sub_zero])
      (by rw [map_sub, ← comm, hv, hb, sub_self])
    exact ⟨v + y, by rw [map_add, hy, add_sub_cancel]⟩

variable {F F' F'' : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- The component of an element of the homotopy colimit at a sequence. -/
def coordinate (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) (n : ℕ) {m : ℕ}
    (σ : Fin (m + 1) →o P) : (hocolim F).X n ⟶ (F.obj (σ 0)).X (n - m) :=
  rowComponent (sequenceBicomplex F) n (n - m) m ≫ component m (n - m) σ

theorem exists_sum_component {m q : ℕ} (z : sequenceTerm F m q) :
    ∃ E : Finset (Fin (m + 1) →o P), z = ∑ σ ∈ E, sequenceIncl F σ q (component m q σ z) := by
  obtain ⟨E, y, hz⟩ := exists_sum_sequenceIncl q z
  refine ⟨E, hz.trans (Finset.sum_congr rfl fun σ hσ => congrArg _ ?_)⟩
  rw [hz, map_sum, Finset.sum_eq_single_of_mem σ hσ fun τ _ hτ => component_incl_of_ne hτ _,
    component_incl_self]

/-- An element of the homotopy colimit is the sum of its components. -/
theorem exists_sum_coordinate (n : ℕ) (x : (hocolim F).X n) :
    ∃ E : ∀ m : Fin (n + 1), Finset (Fin (m + 1) →o P), x = ∑ m : Fin (n + 1), ∑ σ ∈ E m,
      hocolim.ι F σ (n - m) (Nat.sub_add_cancel (Nat.le_of_lt_succ m.2)) (coordinate F n σ x) := by
  choose E hE using fun m : Fin (n + 1) => exists_sum_component
    (rowComponent (sequenceBicomplex F) n (n - m) m x)
  refine ⟨E, (sum_rowComponent (sequenceBicomplex F) x).trans (Finset.sum_congr rfl fun m _ => ?_)⟩
  refine (congrArg _ (hE m)).trans ((map_sum _ _ _).trans ?_)
  rfl

/-- Linear maps on the homotopy colimit agree if they do so on the summands. -/
theorem eq_of_forall_ι {n : ℕ} {A : ModuleCat.{w} K} {f g : (hocolim F).X n ⟶ A}
    (h : ∀ (m q : ℕ) (hq : q + m = n) (σ : Fin (m + 1) →o P) (y : (F.obj (σ 0)).X q),
      f (hocolim.ι F σ q hq y) = g (hocolim.ι F σ q hq y)) (x : (hocolim F).X n) : f x = g x := by
  obtain ⟨E, hx⟩ := exists_sum_coordinate n x
  refine (congrArg f hx).trans (.trans ?_ (congrArg g hx).symm)
  simp only [map_sum, h]

/-- The map of homotopy colimits for a map of diagrams. -/
def objectMap (φ : F ⟶ F'') : hocolim F ⟶ hocolim F'' :=
  hocolimMap OrderHom.id { app x := φ.app x, naturality _ _ f := φ.naturality f }

theorem objectMap_ι (φ : F ⟶ F'') {m n q : ℕ} (hq : q + m = n) (σ : Fin (m + 1) →o P)
    (y : (F.obj (σ 0)).X q) : (objectMap φ).f n (hocolim.ι F σ q hq y) =
      hocolim.ι F'' σ q hq ((φ.app (σ 0)).f q y) :=
  have e : hocolim.ι F σ q hq ≫ (objectMap φ).f n = (φ.app (σ 0)).f q ≫ hocolim.ι F'' σ q hq :=
    ι_hocolimMap OrderHom.id _ σ q hq
  congr($e y)

theorem coordinate_objectMap (φ : F ⟶ F'') {n m : ℕ} (σ : Fin (m + 1) →o P)
    (x : (hocolim F).X n) : coordinate F'' n σ ((objectMap φ).f n x) =
      (φ.app (σ 0)).f (n - m) (coordinate F n σ x) := by
  refine eq_of_forall_ι (f := (objectMap φ).f n ≫ coordinate F'' n σ)
    (g := coordinate F n σ ≫ (φ.app (σ 0)).f (n - m)) (fun m' q hq τ y => ?_) x
  refine (congrArg (coordinate F'' n σ) (objectMap_ι φ hq τ y)).trans ?_
  change component m (n - m) σ (rowComponent (sequenceBicomplex F'') n (n - m) m
      ((sequenceBicomplex F'').ιTotal _ q m' n hq (sequenceIncl F'' τ q ((φ.app (τ 0)).f q y)))) =
    (φ.app (σ 0)).f (n - m) (component m (n - m) σ (rowComponent (sequenceBicomplex F) n (n - m) m
      ((sequenceBicomplex F).ιTotal _ q m' n hq (sequenceIncl F τ q y))))
  by_cases hm : m' = m
  · subst hm
    obtain rfl : q = n - m' := by omega
    refine (congrArg (component m' (n - m') σ) (rowComponent_self _ _ _)).trans (.trans ?_
      (congrArg (fun u => (φ.app (σ 0)).f (n - m') (component m' (n - m') σ u))
        (rowComponent_self _ _ _)).symm)
    by_cases hσ : τ = σ
    · subst hσ
      exact (component_incl_self τ _).trans (congrArg _ (component_incl_self τ y).symm)
    · exact (component_incl_of_ne hσ _).trans
        ((congrArg _ (component_incl_of_ne hσ y)).trans (map_zero _)).symm
  · refine (congrArg (component m (n - m) σ) (rowComponent_ne _ _ hm _)).trans
      ((map_zero _).trans (.symm ?_))
    exact (congrArg (fun u => (φ.app (σ 0)).f (n - m) (component m (n - m) σ u))
      (rowComponent_ne _ _ hm _)).trans ((congrArg _ (map_zero _)).trans (map_zero _))

/-- An element all whose components vanish is zero. -/
theorem eq_zero_of_coordinate {n : ℕ} {x : (hocolim F).X n}
    (h : ∀ (m : ℕ) (σ : Fin (m + 1) →o P), coordinate F n σ x = 0) : x = 0 := by
  obtain ⟨E, hx⟩ := exists_sum_coordinate n x
  refine hx.trans (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun σ _ => ?_)
  rw [h, map_zero]

/-- **Homotopy invariance.**  A map of diagrams that is surjective, with the image of a diagram of
exact complexes as its kernel, gives a quasi-isomorphism of the homotopy colimits. -/
theorem quasiIso_objectMap (i : F' ⟶ F) (φ : F ⟶ F'')
    (hi : ∀ x q, Function.Injective ((i.app x).f q))
    (hφ : ∀ x q, Function.Surjective ((φ.app x).f q))
    (h : ∀ x q a, (φ.app x).f q a = 0 ↔ ∃ b, (i.app x).f q b = a)
    (hF : ∀ x q, (F'.obj x).ExactAt q) : QuasiIso (objectMap φ) := by
  refine quasiIso_of_surjective _ (fun n y => ?_) fun n x hd hx => ?_
  · obtain ⟨E, hy⟩ := exists_sum_coordinate n y
    choose g hg using hφ
    refine ⟨∑ m : Fin (n + 1), ∑ σ ∈ E m, hocolim.ι F σ (n - m)
      (Nat.sub_add_cancel (Nat.le_of_lt_succ m.2)) (g _ _ (coordinate F'' n σ y)),
      .trans ?_ hy.symm⟩
    simp only [map_sum, objectMap_ι, hg]
  · have hc (m : ℕ) (σ : Fin (m + 1) →o P) : ∃ b, (i.app (σ 0)).f (n - m) b = coordinate F n σ x :=
      (h _ _ _).1 ((coordinate_objectMap φ σ x).symm.trans ((congrArg _ hx).trans (map_zero _)))
    choose b hb using hc
    obtain ⟨E, hE⟩ := exists_sum_coordinate n x
    let x' : (hocolim F').X n := ∑ m : Fin (n + 1), ∑ σ ∈ E m, hocolim.ι F' σ (n - m)
      (Nat.sub_add_cancel (Nat.le_of_lt_succ m.2)) (b m σ)
    have hx' : (objectMap i).f n x' = x := by
      refine .trans ?_ hE.symm
      simp only [x', map_sum, objectMap_ι, hb]
    have e : (objectMap i).f (n - 1) ((hocolim F').d n (n - 1) x') = 0 :=
      congr($((objectMap i).comm n (n - 1)) x').symm.trans ((congrArg _ hx').trans hd)
    have hd' : (hocolim F').d n (n - 1) x' = 0 := eq_zero_of_coordinate fun m σ => hi _ _ <|
      (coordinate_objectMap i σ _).symm.trans
        ((congrArg _ e).trans ((map_zero _).trans (map_zero _).symm))
    obtain ⟨w, hw⟩ := exactAt_iff.1 (exactAt_hocolim hF n) x' hd'
    refine ⟨(objectMap i).f (n + 1) w, ?_, eq_zero_of_coordinate fun m σ => ?_⟩
    · refine .trans congr($((objectMap i).comm (n + 1) n) w) ?_
      exact (congrArg _ hw).trans hx'
    · rw [coordinate_objectMap, coordinate_objectMap]
      exact (h _ _ _).2 ⟨_, rfl⟩

end FurtherNotions.HomotopyColimit

end
