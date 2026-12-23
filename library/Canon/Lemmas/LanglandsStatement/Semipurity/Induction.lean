import Canon.Lemmas.LanglandsStatement.Semipurity.ChartModules
import Canon.Lemmas.LanglandsStatement.Semipurity.LocalStep
import Canon.Lemmas.LanglandsStatement.Semipurity.LocalizedCokernel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Local cohomology along a coordinate subspace of a chart

Let `B f` be the basic opens of a chart `W` with ring `A`, and let `Y ⊆ W` be cut out by `c`
coordinates `x_j`, regular in this order, with commuting dual operators. If the sections of `O` on
the basic opens are the localisations of the free `A`-module on `ε` and have no higher extensions,
then the extensions by `O` with supports in `Y` are concentrated in degree `c`, compatibly with
localisation, and there the classes killed by the coordinates are the free `A/(x)`-module on one
class, killed by the operators killing `ε` and the coordinates.

## Main results

* `Semipurity.IsChartConcentrated`: concentration compatible with localisation.
* `Semipurity.IsChartConcentrated.step`: cutting by one regular element.
* `Semipurity.exists_coordinateSocle`: the induction on the number of coordinates.
-/

universe s t w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite SheafOfModules LanglandsStatement

noncomputable section

namespace Semipurity

/-- Cutting a set by an open enlarges the coborder and shrinks the closure. -/
theorem coborder_subset_coborder_diff {X : Type*} [TopologicalSpace X] {Y U : Set X}
    (hU : IsOpen U) : coborder Y ⊆ coborder (Y \ U) := by
  refine Set.compl_subset_compl.2 fun x hx => ⟨closure_mono Set.sdiff_subset hx.1, fun hY => ?_⟩
  exact hx.2 ⟨hY, closure_minimal (fun y hy => hy.2) hU.isClosed_compl hx.1⟩

/-- The complement of an open in a locally closed set is locally closed. -/
theorem isLocallyClosed_diff {X : Type*} [TopologicalSpace X] {Y U : Set X}
    (hY : IsLocallyClosed Y) (hU : IsOpen U) : IsLocallyClosed (Y \ U) :=
  hY.inter hU.isClosed_compl.isLocallyClosed

/-- Reindexing coordinates. -/
theorem CoordinateSocle.comp_equiv {A M ι ι' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {y : ι → A} {ε : M} (h : CoordinateSocle y ε) (e : ι' ≃ ι) : CoordinateSocle (y ∘ e) ε where
  nilpotent i m := h.nilpotent (e i) m
  smul_eq_zero_iff a := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.smul_eq_zero_iff]
  exists_eq_smul m hm := h.exists_eq_smul m fun i => by simpa using hm (e.symm i)

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{w} (SheafOfModules.{u} R)] {A : Type t} [CommRing A] {W : Opens X}
  (ψ : A →+* R.obj.obj (op W)) (B : A → Opens X) (hB : ∀ f, B f ≤ W)
  {Y : Set X} (hY : IsLocallyClosed Y) (O : SheafOfModules.{u} R)

/-- Extensions with supports over the basic opens of a chart are concentrated in one degree, where
they form the localisations of those over the chart. -/
structure IsChartConcentrated (c : ℕ) : Prop where
  subsingleton : ∀ p, p ≠ c → Subsingleton (LocalExt W hY O p)
  subsingleton_basic : ∀ f p, p ≠ c → Subsingleton (LocalExt (B f) hY O p)
  isLocalizedModule : ∀ f, IsLocalizedModule (Submonoid.powers f)
    (chartRes (hV' := hB f) (hB f) : ChartExt ψ le_rfl hY O c →ₗ[A] ChartExt ψ (hB f) hY O c)

variable {ψ B hB hY O} {c : ℕ}

/-- Cutting by an element regular on the degree of concentration raises it by one, the new group
being the cokernel of the localisation. -/
theorem IsChartConcentrated.step (H : IsChartConcentrated ψ B hB hY O c)
    (hBmul : ∀ f g, B (f * g) = B f ⊓ B g) {x : A}
    (hx : IsSMulRegular (ChartExt ψ le_rfl hY O c) x) (hY' : IsLocallyClosed (Y \ ↑(B x))) :
    IsChartConcentrated ψ B hB hY' O (c + 1) ∧
      ∃ δ : ChartExt ψ (hB x) hY O c →ₗ[A] ChartExt ψ le_rfl hY' O (c + 1),
        Function.Surjective δ ∧
        LinearMap.ker δ = LinearMap.range
          (chartRes (hV' := hB x) (hB x) : ChartExt ψ le_rfl hY O c →ₗ[A] _) ∧
        ∀ (s : R.obj.obj (op W)) z, δ (R.obj.map (homOfLE (hB x)).op s • z) =
          R.obj.map (homOfLE (le_refl W)).op s • δ z := by
  have hc : coborder Y ⊆ coborder (Y \ ↑(B x)) := coborder_subset_coborder_diff (B x).isOpen
  have he : closure (Y \ ↑(B x)) ⊆ closure Y := closure_mono Set.sdiff_subset
  have hsub : Y \ ↑(B x) ⊆ Y := Set.sdiff_subset
  have hle : ∀ f, B (f * x) ≤ B f := fun f => (hBmul f x).trans_le inf_le_left
  have hlex : ∀ f, B (f * x) ≤ B x := fun f => (hBmul f x).trans_le inf_le_right
  have hdW : ∀ y ∈ Y \ ↑(B x), y ∉ B x := fun y hy => hy.2
  have hd : ∀ f, ∀ y ∈ Y \ ↑(B x), y ∉ B (f * x) := fun f y hy hy' => hy.2 (hlex f hy')
  have huW : ∀ y ∈ Y, y ∈ W → y ∈ Y \ ↑(B x) ∨ y ∈ B x := fun y hy _ =>
    (em (y ∈ B x)).elim Or.inr fun h => Or.inl ⟨hy, h⟩
  have hu : ∀ f, ∀ y ∈ Y, y ∈ B f → y ∈ Y \ ↑(B x) ∨ y ∈ B (f * x) := fun f y hy hyf =>
    (em (y ∈ B x)).elim (fun h => Or.inr ((hBmul f x).symm ▸ ⟨hyf, h⟩))
      fun h => Or.inl ⟨hy, h⟩
  let ρ : ∀ f, ChartExt ψ le_rfl hY O c →ₗ[A] ChartExt ψ (hB f) hY O c := fun f =>
    chartRes (hB f)
  let σ : ∀ f, ChartExt ψ (hB f) hY O c →ₗ[A] ChartExt ψ (hB (f * x)) hY O c := fun f =>
    chartRes (hle f)
  let τ : ∀ f, ChartExt ψ (hB x) hY O c →ₗ[A] ChartExt ψ (hB (f * x)) hY O c := fun f =>
    chartRes (hlex f)
  have hρ : ∀ f, IsLocalizedModule (Submonoid.powers f) (ρ f) := H.isLocalizedModule
  have := hρ x
  have hσ : ∀ f, IsLocalizedModule (Submonoid.powers x) (σ f) := fun f => by
    have := hρ f
    have : IsLocalizedModule (Submonoid.powers (x * f)) (ρ (f * x)) := mul_comm f x ▸ hρ (f * x)
    exact isLocalizedModule_powers_of_comp (f := x) (x := f) (ρ f) (ρ (f * x)) (σ f)
      fun m => chartRes_res _ _ m
  have hinjW : Function.Injective (ρ x) := injective_of_isSMulRegular (ρ x) hx
  have hinj : ∀ f, Function.Injective (σ f) := fun f => by
    have := hρ f
    have := hσ f
    exact injective_of_isSMulRegular (σ f)
      (isSMulRegular_localizedModule (Submonoid.powers f) (ρ f) hx)
  let δW : ChartExt ψ (hB x) hY O c →ₗ[A] ChartExt ψ le_rfl hY' O (c + 1) :=
    chartConnecting hc he hsub (hB x) hdW huW
  let δ : ∀ f, ChartExt ψ (hB (f * x)) hY O c →ₗ[A] ChartExt ψ (hB f) hY' O (c + 1) := fun f =>
    chartConnecting hc he hsub (hle f) (hd f) (hu f)
  have hW := shortExact_supportStep R hY hY' (hB x) hc he hsub hdW huW
  have hS := fun f => shortExact_supportStep R hY hY' (hle f) hc he hsub (hd f) (hu f)
  have hsurjW : Function.Surjective δW := connecting_surjective hW O H.subsingleton
  have hsurj : ∀ f, Function.Surjective (δ f) := fun f =>
    connecting_surjective (hS f) O (H.subsingleton_basic f)
  have hkerW : LinearMap.ker δW = LinearMap.range (ρ x) := by
    ext z; exact connecting_eq_zero_iff hW O z
  have hker : ∀ f, LinearMap.ker (δ f) = LinearMap.range (σ f) := fun f => by
    ext z; exact connecting_eq_zero_iff (hS f) O z
  refine ⟨⟨fun p hp => subsingleton_ext_of_concentrated hW O (H.subsingleton_basic x)
      H.subsingleton hinjW hp,
    fun f p hp => subsingleton_ext_of_concentrated (hS f) O (H.subsingleton_basic (f * x))
      (H.subsingleton_basic f) (hinj f) hp, fun f => ?_⟩,
    δW, hsurjW, hkerW, fun s z => chartConnecting_smul hc he hsub (hB x) hdW huW s z⟩
  have := hρ f
  have := hρ (f * x)
  exact isLocalizedModule_cokernel (f := f) (x := x) (ρ f) (ρ x) (ρ (f * x)) (τ f)
    (fun m => chartRes_res _ _ m) (σ f) (fun m => chartRes_res _ _ m) δW (δ f)
    (chartRes (hB f)) hsurjW hkerW (hsurj f) (hker f)
    fun z => (chartConnecting_res hc he hsub (hB x) hdW huW (hle f) (hd f) (hu f) (hlex f)
      (hB f) z).symm

variable {k : Type s} [Field k] [CharZero k] [Algebra k A] {n : ℕ}

/-- Along a subspace cut by coordinates, extensions with supports are concentrated in the
codimension, where the socle of the coordinates has one generator. -/
theorem exists_coordinateSocle (hBmul : ∀ f g, B (f * g) = B f ⊓ B g)
    {hW : IsLocallyClosed (W : Set X)} (H₀ : IsChartConcentrated ψ B hB hW O 0)
    {ε₀ : ChartExt ψ le_rfl hW O 0} (hε₀ : CoordinateSocle (Fin.elim0 : Fin 0 → A) ε₀)
    {m : ℕ} (x : Fin m → A) (D : Fin m → R.obj.obj (op W)) (δ : Fin m → Derivation k A A)
    (hD : ∀ i a, D i * ψ a = ψ a * D i + ψ (δ i a)) (hDD : ∀ i j, Commute (D i) (D j))
    (hdual : ∀ i, δ i (x i) = 1) (hortho : Pairwise fun i j => δ i (x j) = 0)
    (hreg : ∀ j, IsSMulRegular (A ⧸ Ideal.span (x '' Set.Iio j)) (x j)) :
    ∀ (Y : Set X) (hY : IsLocallyClosed Y), Y = (W : Set X) \ ⋃ j, ↑(B (x j)) →
      IsChartConcentrated ψ B hB hY O m ∧ ∃ ε : ChartExt ψ le_rfl hY O m, CoordinateSocle x ε ∧
        ∀ (D₀ : R.obj.obj (op W)) (δ₀ : Derivation k A A),
          (∀ a, D₀ * ψ a = ψ a * D₀ + ψ (δ₀ a)) → (∀ j, δ₀ (x j) = 0) →
          R.obj.map (homOfLE (le_refl W)).op D₀ • ε₀ = 0 →
          R.obj.map (homOfLE (le_refl W)).op D₀ • ε = 0 := by
  induction m with
  | zero =>
    intro Y hY hYeq
    obtain rfl : Y = W := by simp [hYeq]
    obtain rfl : x = Fin.elim0 := funext fun i => i.elim0
    exact ⟨H₀, ε₀, hε₀, fun D₀ δ₀ _ _ h => h⟩
  | succ m ih =>
    intro Y hY hYeq
    have hreg' : ∀ j : Fin m, IsSMulRegular
        (A ⧸ Ideal.span ((x ∘ Fin.castSucc) '' Set.Iio j)) (x j.castSucc) := fun j => by
      rw [Set.image_comp, Fin.image_castSucc_Iio]
      exact hreg j.castSucc
    have hlast : IsSMulRegular (A ⧸ Ideal.span (Set.range (x ∘ Fin.castSucc)))
        (x (Fin.last m)) := by
      rw [Set.range_comp, show Set.range (Fin.castSucc : Fin m → Fin (m + 1)) =
        Set.Iio (Fin.last m) by ext i; simp [Fin.range_castSucc, Fin.lt_def]]
      exact hreg (Fin.last m)
    obtain ⟨H, ε, hε, hor⟩ := ih (x ∘ Fin.castSucc) (D ∘ Fin.castSucc) (δ ∘ Fin.castSucc)
      (fun i => hD _) (fun i j => hDD _ _) (fun i => hdual _)
      (fun i j hij => hortho (Fin.castSucc_injective m |>.ne hij)) hreg' _
      (isLocallyClosed_diff hW (isOpen_iUnion fun j => (B ((x ∘ Fin.castSucc) j)).isOpen)) rfl
    obtain rfl : Y = ((W : Set X) \ ⋃ j, ↑(B ((x ∘ Fin.castSucc) j))) \ ↑(B (x (Fin.last m))) := by
      rw [hYeq, Set.sdiff_sdiff]
      congr 1
      ext y
      simp [Fin.exists_fin_succ']
    obtain ⟨H', q, hq, hqker, hqsmul⟩ :=
      H.step hBmul (hε.isSMulRegular hlast) hY
    let : Module k (ChartExt ψ le_rfl
        (isLocallyClosed_diff hW (isOpen_iUnion fun j => (B ((x ∘ Fin.castSucc) j)).isOpen)) O m) :=
      Module.compHom _ (algebraMap k A)
    have : IsScalarTower k A (ChartExt ψ le_rfl
        (isLocallyClosed_diff hW (isOpen_iUnion fun j => (B ((x ∘ Fin.castSucc) j)).isOpen)) O m) :=
      ⟨fun r a α => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let act : R.obj.obj (op W) → ChartExt ψ le_rfl
        (isLocallyClosed_diff hW (isOpen_iUnion fun j => (B ((x ∘ Fin.castSucc) j)).isOpen)) O m →
        ChartExt ψ le_rfl
        (isLocallyClosed_diff hW (isOpen_iUnion fun j => (B ((x ∘ Fin.castSucc) j)).isOpen)) O m :=
      fun s α => R.obj.map (homOfLE (le_refl W)).op s • α
    let d : Fin m → Module.End k _ := fun i =>
      { toFun := act (D i.castSucc)
        map_add' := smul_add _
        map_smul' := fun r α => by
          change R.obj.map _ _ • algebraMap k A r • α = algebraMap k A r • _
          rw [smul_smul_chartExt (hD i.castSucc), Derivation.map_algebraMap, zero_smul, add_zero] }
    have := H.isLocalizedModule (x (Fin.last m))
    have hsocle := hε.step (δ ∘ Fin.castSucc) d
      (fun i a α => smul_smul_chartExt (hD i.castSucc) a α)
      (fun i j => LinearMap.ext fun α => by
        change act _ (act _ α) = act _ (act _ α)
        simp only [act, smul_smul, ← map_mul, (hDD i.castSucc j.castSucc).eq])
      (fun i => hdual _) (fun i j hij => hortho (Fin.castSucc_injective m |>.ne hij))
      (fun i => hortho (Fin.castSucc_ne_last i))
      (chartRes (hV' := hB (x (Fin.last m))) (hB _)) q hq hqker hlast
    have hcomp : x = (fun o : Option (Fin m) => o.elim (x (Fin.last m)) (x ∘ Fin.castSucc)) ∘
        finSuccEquivLast := by
      funext i
      induction i using Fin.lastCases <;> simp
    refine ⟨H', q (IsLocalizedModule.mk'
      (chartRes (hV' := hB (x (Fin.last m))) (hB _)) ε
      (⟨_, Submonoid.mem_powers (x (Fin.last m))⟩ : Submonoid.powers (x (Fin.last m)))),
      ?_, fun D₀ δ₀ hD₀ hδ₀ h₀ => ?_⟩
    · have h := hsocle.comp_equiv finSuccEquivLast
      convert h using 1
      exact hcomp
    rw [← hqsmul]
    refine (congrArg q ?_).trans (map_zero q)
    exact leibniz_mk'_eq_zero (chartRes (hV' := hB (x (Fin.last m))) (hB _)) δ₀
      (DistribSMul.toAddMonoidHom _ (R.obj.map (homOfLE (le_refl W)).op D₀))
      (DistribSMul.toAddMonoidHom _ (R.obj.map (homOfLE (hB (x (Fin.last m)))).op D₀))
      (fun α => (chartRes_smul (hB _) D₀ α).symm) (smul_smul_chartExt hD₀) (hδ₀ _)
      (hor D₀ δ₀ hD₀ (fun j => hδ₀ _) h₀)

end Semipurity
