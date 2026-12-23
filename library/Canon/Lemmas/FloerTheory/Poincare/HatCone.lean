/-
The cone of the first map of an ordered pair has the hat rank of the third complex at most.
-/
import Canon.Lemmas.FloerTheory.Poincare.ConeCount
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra

/-!
# The hat rank of a cone

In an ordered pair of maps the first one is, up to a homotopy, an inclusion onto the kernel of
the second, which is onto.  So the cone of the first map has hat homology of dimension at most
that of the third complex.

## Main results

* `FloerTheory.Poincare.finrank_ker_cone_le`: the linear algebra.
* `FloerTheory.Poincare.hasHatRankLE_cone_of_orderedData`: the bound for an ordered pair.
-/

open Module HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Surgery
  FloerAnalysis.Surgery.Plus

noncomputable section

namespace FloerTheory.Poincare

/-- Over the field with two elements, a map homotopic to an inclusion onto the kernel of a chain
map onto a complex has a cone with homology at most that of the complex. -/
theorem finrank_ker_cone_le {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    [FiniteDimensional (ZMod 2) A] [FiniteDimensional (ZMod 2) B] [FiniteDimensional (ZMod 2) C]
    {dA : A →ₗ[ZMod 2] A} {dB : B →ₗ[ZMod 2] B} {dC : C →ₗ[ZMod 2] C} {f k : A →ₗ[ZMod 2] B}
    {g : B →ₗ[ZMod 2] C} (hg : ∀ b, g (dB b) = dC (g b)) (hsurj : Function.Surjective g)
    (hinj : Function.Injective (f + dB ∘ₗ k + k ∘ₗ dA))
    (hex : Function.Exact (f + dB ∘ₗ k + k ∘ₗ dA) g) {n : ℕ}
    (hn : finrank (ZMod 2) (LinearMap.ker dC) ≤ n + finrank (ZMod 2) (LinearMap.range dC))
    {D : Module.End (ZMod 2) (A × B)} (hD : ∀ x y, D (x, y) = (dA x, f x + dB y)) :
    finrank (ZMod 2) (LinearMap.ker D) ≤ n + finrank (ZMod 2) (LinearMap.range D) := by
  set g₁ := f + dB ∘ₗ k + k ∘ₗ dA with hg₁
  let T : (A × B) ≃ₗ[ZMod 2] (A × B) := LinearEquiv.ofLinearMap
    ((LinearMap.fst (ZMod 2) A B).prod (LinearMap.snd (ZMod 2) A B + k ∘ₗ LinearMap.fst _ A B))
    ((LinearMap.fst (ZMod 2) A B).prod (LinearMap.snd (ZMod 2) A B + k ∘ₗ LinearMap.fst _ A B))
    (by ext x <;> simp [ZModModule.add_self]) (by ext x <;> simp [ZModModule.add_self])
  let W := (LinearMap.range D).map T.toLinearMap
  let π : W →ₗ[ZMod 2] C := g ∘ₗ LinearMap.snd (ZMod 2) A B ∘ₗ W.subtype
  have hW : ∀ p, T (D (T p)) ∈ W := fun p => Submodule.mem_map_of_mem (LinearMap.mem_range_self D _)
  have hT : ∀ x y, T (D (T (x, y))) = (dA x, g₁ x + dB y) := fun x y => by
    have hT' : ∀ a b, T (a, b) = (a, b + k a) := fun a b => rfl
    rw [hT', hD, hT', hg₁]
    refine Prod.ext rfl ?_
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
    abel
  have hC : LinearMap.range dC ≤ LinearMap.range π := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := hsurj c
    refine ⟨⟨_, hW (0, b)⟩, ?_⟩
    simp [π, hT, hg]
  let j : A →ₗ[ZMod 2] LinearMap.ker π :=
    { toFun := fun x =>
        ⟨⟨_, hW (x, 0)⟩, LinearMap.mem_ker.2 (by simp [π, hT, hex.apply_apply_eq_zero])⟩
      map_add' := fun x x' => Subtype.ext (Subtype.ext (by simp [hT]))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (by simp [hT])) }
  have hj : Function.Injective j := fun x x' h => hinj <| by
    have := congrArg (fun z : LinearMap.ker π => z.1.1.2) h
    simpa [j, hT] using this
  have h1 := π.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono hC
  have h3 := LinearMap.finrank_le_finrank_of_injective hj
  have hWD : finrank (ZMod 2) W = finrank (ZMod 2) (LinearMap.range D) :=
    LinearEquiv.finrank_map_eq T _
  have h4 := D.finrank_range_add_finrank_ker
  have h5 := g.finrank_range_add_finrank_ker
  have h6 := dC.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hex.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hinj] at h5
  rw [Module.finrank_prod] at h4
  omega

variable {GA GB GC : Type*} [Finite GA] [Finite GB] [Finite GC]
  {cA : GA → GA → ℤ → ZMod 2} {cB : GB → GB → ℤ → ZMod 2} {cC : GC → GC → ℤ → ZMod 2}
  {f : GA → GB → ℤ → ZMod 2} {g : GB → GC → ℤ → ZMod 2} {H : GA → GC → ℤ → ZMod 2}
  {e : GA ⊕ GC ≃ GB} {lt : GA ⊕ GC → GA ⊕ GC → Prop} [IsStrictOrder (GA ⊕ GC) lt]

/-- **The cone of the first map of an ordered pair** has hat homology at most that of the third
complex. -/
theorem hasHatRankLE_cone_of_orderedData (D : OrderedData cA cB cC f g H e lt) {n : ℕ}
    (hn : finrank (ZMod 2) (LinearMap.ker (hatMap cC)) ≤
      n + finrank (ZMod 2) (LinearMap.range (hatMap cC))) :
    HasHatRankLE (coneCoeff cA cB f) n := by
  have h₂ : ∀ v, hatMap g (hatMap cB v) = hatMap cC (hatMap g v) := fun v => by
    rw [hatMap_hatMap D.cB_neg D.g_neg, hatMap_hatMap D.g_neg D.cC_neg, D.g_comm]
  have hH : ∀ v, hatMap g (hatMap f v) + hatMap cC (hatMap H v) + hatMap H (hatMap cA v) = 0 :=
    fun v => by
    rw [hatMap_hatMap D.H_neg D.cC_neg, hatMap_hatMap D.cA_neg D.H_neg,
      hatMap_hatMap D.f_neg D.g_neg, ← D.null, hatMap_add (fun x y _ => convolve_of_neg cA H x y)
        (fun x y _ => convolve_of_neg H cC x y), LinearMap.add_apply, add_right_comm,
      add_assoc, ZModModule.add_self]
  obtain ⟨R, hR, hinj, hex⟩ := exists_shortExact_of_ordered e lt (hatMap f) (hatMap g) (hatMap H)
    (LinearMap.ext h₂ : hatMap g ∘ₗ hatMap cB = hatMap cC ∘ₗ hatMap g)
    (LinearMap.ext hH : hatMap g ∘ₗ hatMap f + hatMap cC ∘ₗ hatMap H + hatMap H ∘ₗ hatMap cA = 0)
    (fun x => by rw [hatMap_single D.f_neg, D.f_diag]; exact isUnit_one)
    (fun x x' h h' => D.f_lower x x' h (by rwa [hatMap_single D.f_neg] at h'))
    (fun y => by rw [hatMap_single D.g_neg, D.g_diag]; exact isUnit_one)
    (fun y y' h h' => D.g_lower y y' h (by rwa [hatMap_single D.g_neg] at h'))
    (fun y x h => D.cB_lower y x (by rwa [hatMap_single D.cB_neg] at h))
    (fun x y h => D.H_lower x y (by rwa [hatMap_single D.H_neg] at h))
  let Ψ : ((GA ⊕ GB) × Flavour.hat.levels →₀ ZMod 2) ≃ₗ[ZMod 2]
      (GA →₀ ZMod 2) × (GB →₀ ZMod 2) :=
    LinearEquiv.ofBijective
      (((hatEquiv GA).toLinearMap ∘ₗ coneFst (ZMod 2) GA GB _).prod
        ((hatEquiv GB).toLinearMap ∘ₗ coneSnd (ZMod 2) GA GB _))
      ⟨fun u u' h => cone_ext ((hatEquiv GA).injective (congrArg Prod.fst h))
          ((hatEquiv GB).injective (congrArg Prod.snd h)),
        fun p => ⟨coneInl _ GA GB _ ((hatEquiv GA).symm p.1) +
            coneInr _ GA GB _ ((hatEquiv GB).symm p.2),
          Prod.ext (by simp [map_add, cone_proj_incl.1, cone_proj_incl.2.2.1])
            (by simp [map_add, cone_proj_incl.2.1, cone_proj_incl.2.2.2])⟩⟩
  set L := levelMap (coneCoeff cA cB f) Flavour.hat.levels
  let Dh : Module.End (ZMod 2) ((GA →₀ ZMod 2) × (GB →₀ ZMod 2)) := Ψ.conj L
  have hDh : ∀ x y, Dh (x, y) = (hatMap cA x, hatMap f x + hatMap cB y) := fun x y => by
    obtain ⟨u, hu⟩ := Ψ.surjective (x, y)
    obtain ⟨e₁, e₂⟩ := cone_differential (isSummable_hat_plus D.cA_neg).1
      (isSummable_hat_plus D.cB_neg).1 (isSummable_hat_plus D.f_neg).1 u
    have hx : hatEquiv GA (coneFst _ GA GB _ u) = x := congrArg Prod.fst hu
    have hy : hatEquiv GB (coneSnd _ GA GB _ u) = y := congrArg Prod.snd hu
    rw [LinearEquiv.conj_apply_apply, ← hu, Ψ.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · show hatEquiv GA (coneFst _ GA GB _ (L u)) = _
      rw [e₁, map_neg, ZModModule.neg_eq_self, ← hx, hatMap_hatEquiv]
    · show hatEquiv GB (coneSnd _ GA GB _ (L u)) = _
      rw [e₂, map_add, ← hx, ← hy]
      simp only [hatMap_hatEquiv]
  have h := finrank_ker_cone_le (k := R ∘ₗ hatMap H) h₂ (fun c => ⟨R c, hR c⟩) hinj hex hn hDh
  have hk : LinearMap.ker Dh = (LinearMap.ker L).map Ψ.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext p
    simp [Dh, LinearEquiv.conj_apply_apply]
  have hr : LinearMap.range Dh = (LinearMap.range L).map Ψ.toLinearMap := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨Ψ.symm q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨Ψ u, by simp [Dh, LinearEquiv.conj_apply_apply]⟩
  rw [hk, hr, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq] at h
  exact h

end FloerTheory.Poincare

end
