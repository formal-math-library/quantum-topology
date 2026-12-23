/-
The cohomology of a tower of subcomplexes with pure layers.
-/
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Towers with pure layers

A descending tower `F (r + 1) ⟶ F r` of cochain complexes with layers `gr r` has connecting maps
between consecutive layers, the composite of the connecting map of a step and the projection of
the next.  If an exact functor sees the cohomology of the layer `r` in the one degree `r + e`,
the tower stops above and has no layers below `0`, then the cohomology of `F 0` is that of the
complex of the connecting maps.

## Main definitions

* `FloerLinks.PureTower.connecting`, `FloerLinks.PureTower.differential`

## Main results

* `FloerLinks.PureTower.differential_comp`
* `FloerLinks.PureTower.nonempty_homology_iso`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

noncomputable section

namespace FloerLinks.PureTower

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {A : Type u'} [Category.{v'} A] [Abelian A] (E : C ⥤ A) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  {F gr : ℤ → CochainComplex C ℤ} {ι : ∀ r, F (r + 1) ⟶ F r} {π : ∀ r, F r ⟶ gr r}
  {w : ∀ r, ι r ≫ π r = 0} (hS : ∀ r, (ShortComplex.mk (ι r) (π r) (w r)).ShortExact)

/-- The connecting map from a layer to the next: the connecting map of the step followed by the
projection of the next step. -/
def connecting (r r' : ℤ) (h : r + 1 = r') :
    Q.obj (gr r) ⟶ (Q.obj (gr r'))⟦(1 : ℤ)⟧ :=
  triangleOfSESδ (hS r) ≫ (Q.map (π (r + 1) ≫ eqToHom (congrArg gr h)))⟦(1 : ℤ)⟧'

/-- With no rewriting of the index the connecting map is the composite itself. -/
@[simp]
theorem connecting_eq (r : ℤ) :
    connecting hS r (r + 1) rfl = triangleOfSESδ (hS r) ≫ (Q.map (π (r + 1)))⟦(1 : ℤ)⟧' := by
  simp [connecting]

/-- The map induced by the connecting map of two layers on the cohomology seen by `E`. -/
def differential (r r' : ℤ) (h : r + 1 = r') (m m' : ℤ) (hm : m + 1 = m') :
    E.obj ((homologyFunctor C m).obj (Q.obj (gr r))) ⟶
      E.obj ((homologyFunctor C m').obj (Q.obj (gr r'))) :=
  E.map ((homologyFunctor C 0).shiftMap (connecting hS r r' h) m m' (by omega))

omit [Abelian A] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- The connecting map on cohomology factors through the cohomology of the tower. -/
theorem differential_eq (r m m' : ℤ) (hm : m + 1 = m') :
    differential E hS r (r + 1) rfl m m' hm =
      E.map (HomologySequence.δ (triangleOfSES (hS r)) m m' hm) ≫
        E.map ((homologyFunctor C m').map (Q.map (π (r + 1)))) := by
  refine Eq.trans (congrArg (fun f => E.map f) ?_) (E.map_comp _ _)
  rw [connecting_eq, Functor.shiftMap_comp]
  rfl

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- **Two consecutive connecting maps compose to zero.** -/
theorem differential_comp (r r' r'' : ℤ) (h : r + 1 = r') (h' : r' + 1 = r'') (m m' m'' : ℤ)
    (hm : m + 1 = m') (hm' : m' + 1 = m'') :
    differential E hS r r' h m m' hm ≫ differential E hS r' r'' h' m' m'' hm' = 0 := by
  subst h h'
  rw [differential_eq, differential_eq]
  have z : (homologyFunctor C m').map (Q.map (π (r + 1))) ≫
      HomologySequence.δ (triangleOfSES (hS (r + 1))) m' m'' hm' = 0 :=
    HomologySequence.comp_δ _ (triangleOfSES_distinguished (hS (r + 1))) m' m'' hm'
  have z' : E.map ((homologyFunctor C m').map (Q.map (π (r + 1)))) ≫
      E.map (HomologySequence.δ (triangleOfSES (hS (r + 1))) m' m'' hm') = 0 :=
    (E.map_comp _ _).symm.trans ((congrArg (fun f => E.map f) z).trans (E.map_zero _ _))
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) z').trans zero_comp))) comp_zero

/-- The cohomology in degree `m` seen by `E`. -/
private abbrev val (K : CochainComplex C ℤ) (m : ℤ) : A :=
  E.obj ((homologyFunctor C m).obj (Q.obj K))

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem isZero_val {K : CochainComplex C ℤ} (h : IsZero K) (m : ℤ) :
    IsZero (val E K m) :=
  E.map_isZero ((homologyFunctor C m).map_isZero (Q.map_isZero h))

/-- A step is an isomorphism in a degree where the neighbouring cohomology of its layer
vanishes. -/
private theorem isIso_step (hS : ∀ r, (ShortComplex.mk (ι r) (π r) (w r)).ShortExact)
    {r m m₀ : ℤ} (hm : m₀ + 1 = m) (h₀ : IsZero (val E (gr r) m₀))
    (h₁ : IsZero (val E (gr r) m)) :
    IsIso (E.map ((homologyFunctor C m).map (Q.map (ι r)))) := by
  have hT := triangleOfSES_distinguished (hS r)
  have hmono : Mono (E.map ((homologyFunctor C m).map (Q.map (ι r)))) :=
    ((HomologySequence.exact₁ _ hT m₀ m hm).map E).mono_g (h₀.eq_of_src _ _)
  have hepi : Epi (E.map ((homologyFunctor C m).map (Q.map (ι r)))) :=
    ((HomologySequence.exact₂ _ hT m).map E).epi_f (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cohomology of a tower that stops above vanishes below the degrees of its layers. -/
private theorem isZero_of_lt (hS : ∀ r, (ShortComplex.mk (ι r) (π r) (w r)).ShortExact) (e c : ℤ)
    (htop : ∀ r, c < r → IsZero (F r))
    (hpure : ∀ r m, m ≠ r + e → IsZero (val E (gr r) m)) :
    ∀ r m, m < r + e → IsZero (val E (F r) m) := by
  suffices ∀ (k : ℕ) (r m : ℤ), c < r + k → m < r + e → IsZero (val E (F r) m) from
    fun r m h => this (c + 1 - r).toNat r m (by omega) h
  intro k
  induction k with
  | zero => exact fun r m h _ => isZero_val E (htop r (by omega)) m
  | succ k ih =>
    intro r m h hlt
    have := isIso_step E hS (r := r) (m := m) (m₀ := m - 1) (by omega)
      (hpure r _ (by omega)) (hpure r _ (by omega))
    exact (ih (r + 1) m (by omega) (by omega)).of_iso
      (asIso (E.map ((homologyFunctor C m).map (Q.map (ι r))))).symm

/-- Between two levels of the tower the cohomology is constant in a degree where the layers in
between have none next to it. -/
private theorem nonempty_iso_of_le
    (hS : ∀ r, (ShortComplex.mk (ι r) (π r) (w r)).ShortExact) (m : ℤ) {a b : ℤ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → IsZero (val E (gr s) (m - 1)) ∧ IsZero (val E (gr s) m)) :
    Nonempty (val E (F b) m ≅ val E (F a) m) := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨Iso.refl _⟩
  | succ b hab ih =>
    obtain ⟨i⟩ := ih fun s hs hs' => h s hs (by omega)
    obtain ⟨h₀, h₁⟩ := h b hab (by omega)
    have := isIso_step E hS (r := b) (m := m) (m₀ := m - 1) (by omega) h₀ h₁
    exact ⟨asIso (E.map ((homologyFunctor C m).map (Q.map (ι b)))) ≪≫ i⟩

/-- **The cohomology of a tower with pure layers is that of the complex of the connecting maps.** -/
theorem nonempty_homology_iso (e c : ℤ) (htop : ∀ r, c < r → IsZero (F r))
    (hneg : ∀ r, r < 0 → IsZero (gr r))
    (hpure : ∀ r m, m ≠ r + e → IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (gr r)))))
    (r₀ r r₁ : ℤ) (h₀ : r₀ + 1 = r) (h₁ : r + 1 = r₁) (hr : 0 ≤ r) (m₀ m m₁ : ℤ)
    (em : m = r + e) (hm₀ : m₀ + 1 = m) (hm₁ : m + 1 = m₁) :
    Nonempty (E.obj ((homologyFunctor C m).obj (Q.obj (F 0))) ≅
      (ShortComplex.mk (differential E hS r₀ r h₀ m₀ m hm₀) (differential E hS r r₁ h₁ m m₁ hm₁)
        (differential_comp E hS r₀ r r₁ h₀ h₁ m₀ m m₁ hm₀ hm₁)).homology) := by
  subst h₀ h₁
  have hlow := isZero_of_lt E hS e c htop hpure
  have hT₀ := triangleOfSES_distinguished (hS r₀)
  have hT₁ := triangleOfSES_distinguished (hS (r₀ + 1))
  let d₀ := E.map (HomologySequence.δ (triangleOfSES (hS r₀)) m₀ m hm₀)
  let p := E.map ((homologyFunctor C m).map (Q.map (π (r₀ + 1))))
  let d₁ := E.map (HomologySequence.δ (triangleOfSES (hS (r₀ + 1))) m m₁ hm₁)
  let p' := E.map ((homologyFunctor C m₁).map (Q.map (π (r₀ + 1 + 1))))
  let j := E.map ((homologyFunctor C m).map (Q.map (ι r₀)))
  have hp : Mono p :=
    ((HomologySequence.exact₂ _ hT₁ m).map E).mono_g
      ((hlow (r₀ + 1 + 1) m (by omega)).eq_of_src _ _)
  have hp' : Mono p' :=
    ((HomologySequence.exact₂ _ (triangleOfSES_distinguished (hS (r₀ + 1 + 1))) m₁).map E).mono_g
      ((hlow (r₀ + 1 + 1 + 1) m₁ (by omega)).eq_of_src _ _)
  have hker₀ := (HomologySequence.exact₃ _ hT₁ m m₁ hm₁).map E
  have hcok₀ := (HomologySequence.exact₁ _ hT₀ m₀ m hm₀).map E
  have hpd : p ≫ d₁ = 0 := ShortComplex.zero ((ShortComplex.mk _ _
    (HomologySequence.comp_δ _ hT₁ m m₁ hm₁)).map E)
  have hdj : d₀ ≫ j = 0 := ShortComplex.zero ((ShortComplex.mk _ _
    (HomologySequence.δ_comp _ hT₀ m₀ m hm₀)).map E)
  have hker : (ShortComplex.mk p d₁ hpd).Exact := hker₀
  have hcok : (ShortComplex.mk d₀ j hdj).Exact := hcok₀
  have : Mono (ShortComplex.mk p d₁ hpd).f := hp
  have hj : Epi j :=
    ((HomologySequence.exact₂ _ hT₀ m).map E).epi_f ((hpure r₀ m (by omega)).eq_of_tgt _ _)
  have : Epi (ShortComplex.mk d₀ j hdj).g := hj
  let S := ShortComplex.mk (differential E hS r₀ (r₀ + 1) rfl m₀ m hm₀)
    (differential E hS (r₀ + 1) (r₀ + 1 + 1) rfl m m₁ hm₁)
    (differential_comp E hS r₀ _ _ rfl rfl m₀ m m₁ hm₀ hm₁)
  have hg : S.g = d₁ ≫ p' := differential_eq E hS (r₀ + 1) m m₁ hm₁
  have hi' : IsLimit (KernelFork.ofι (f := S.g) p (by
      rw [hg]; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hpd).trans zero_comp))) :=
    KernelFork.IsLimit.ofι' p _ fun k hk =>
      ⟨hker.lift k ((cancel_mono p').1 (by rw [hg] at hk; exact (Category.assoc _ _ _).trans (hk.trans zero_comp.symm))), hker.lift_f _ _⟩
  have hf' : hi'.lift (KernelFork.ofι S.f S.zero) = d₀ := by
    apply (cancel_mono p).1
    exact (Fork.IsLimit.lift_ι hi').trans (differential_eq E hS r₀ m₀ m hm₀)
  let L : S.LeftHomologyData :=
    { K := val E (F (r₀ + 1)) m
      H := val E (F r₀) m
      i := p
      π := j
      wi := by rw [hg]; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hpd).trans zero_comp)
      hi := hi'
      wπ := by rw [hf']; exact hdj
      hπ := CokernelCofork.IsColimit.ofπ' j _ fun k hk =>
        ⟨hcok.desc k (by rw [hf'] at hk; exact hk), hcok.g_desc _ _⟩ }
  obtain ⟨i₀⟩ : Nonempty (val E (F r₀) m ≅ val E (F 0) m) := by
    rcases le_or_gt 0 r₀ with h | h
    · exact nonempty_iso_of_le E hS m h fun s hs hs' =>
        ⟨hpure s _ (by omega), hpure s _ (by omega)⟩
    · obtain rfl : r₀ = -1 := by omega
      obtain ⟨i⟩ := nonempty_iso_of_le E hS m (a := -1) (b := 0) (by omega) fun s _ hs =>
        ⟨isZero_val E (hneg s hs) _, isZero_val E (hneg s hs) _⟩
      exact ⟨i.symm⟩
  exact ⟨i₀.symm ≪≫ L.homologyIso.symm⟩

end FloerLinks.PureTower

end
