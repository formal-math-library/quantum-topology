import Canon.Lemmas.FurtherNotions.FermionTwist.Signs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units

/-!
# The double covering of a sign system

The signs between the near points of a space are the transition functions of a double covering.

## Main definitions

* `FurtherNotions.SignSystem.Cover τ`: the double covering.

## Main results

* `FurtherNotions.SignSystem.Cover.isProperMap_point`: the covering is a proper map.
* `FurtherNotions.SignSystem.Cover.isFibrewiseConnected`: its fibres over a space of parameters are
  connected locally if those of the space are.
-/

open Filter Set Topology

namespace FurtherNotions.SignSystem

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {τ : SignSystem X}

/-- The double covering of a space with signs. -/
structure Cover (τ : SignSystem X) where
  /-- The point of the space. -/
  point : X
  /-- The sheet. -/
  sheet : ℤˣ

namespace Cover

/-- The point above `y` on the same sheet as `a`. -/
def near (a : Cover τ) (y : X) : Cover τ := ⟨y, a.sheet * τ.sign a.point y⟩

instance : TopologicalSpace (Cover τ) := .mkOfNhds fun a => (𝓝 a.point).map a.near

instance : Neg (Cover τ) := ⟨fun a => ⟨a.point, -a.sheet⟩⟩

theorem sheet_neg (a : Cover τ) : (-a).sheet = -a.sheet := rfl

theorem near_neg (a : Cover τ) (y : X) : (-a).near y = -a.near y :=
  congrArg (mk y) (neg_mul _ _)

theorem near_self (a : Cover τ) : a.near a.point = a :=
  congrArg (mk a.point) (by rw [τ.sign_self, mul_one])

theorem eventually_near_near (a : Cover τ) :
    ∀ᶠ y in 𝓝 a.point, ∀ᶠ z in 𝓝 y, (a.near y).near z = a.near z :=
  (τ.sign_mul a.point).mono fun _ hy => hy.mono fun z hz =>
    congrArg (mk z) ((mul_assoc _ _ _).trans (congrArg _ hz.symm))

theorem nhds_eq (a : Cover τ) : 𝓝 a = (𝓝 a.point).map a.near := by
  refine TopologicalSpace.nhds_mkOfNhds _ a (fun a s hs => ?_) fun a s hs => ?_
  · have := mem_of_mem_nhds (mem_map.1 hs)
    rwa [mem_preimage, a.near_self] at this
  · refine eventually_map.2 ?_
    filter_upwards [a.eventually_near_near, eventually_eventually_nhds.2 (mem_map.1 hs)]
      with y hy hy'
    exact (hy.and hy').mono fun z hz => mem_preimage.2 (hz.1 ▸ hz.2)

theorem eventually_nhds {P : Cover τ → Prop} {a : Cover τ} :
    (∀ᶠ b in 𝓝 a, P b) ↔ ∀ᶠ y in 𝓝 a.point, P (a.near y) := by
  rw [nhds_eq, eventually_map]

theorem continuous_point : Continuous (point (τ := τ)) :=
  continuous_iff_continuousAt.2 fun a => by
    rw [ContinuousAt, nhds_eq, tendsto_map'_iff]
    exact tendsto_id

theorem continuous_neg : Continuous (-· : Cover τ → Cover τ) :=
  continuous_iff_continuousAt.2 fun a => by
    rw [ContinuousAt, nhds_eq, nhds_eq, tendsto_map'_iff]
    exact tendsto_map.congr a.near_neg

/-- The covering is a proper map. -/
theorem isProperMap_point : IsProperMap (point (τ := τ)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_point, fun C hC => ?_,
    fun x => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun x hx => ?_)
    have key (ε : ℤˣ) : ∀ᶠ a in 𝓝 (⟨x, ε⟩ : Cover τ), a ∉ C :=
      hC.isOpen_compl.eventually_mem fun hC => hx ⟨_, hC, rfl⟩
    filter_upwards [eventually_all.2 fun ε => eventually_nhds.1 (key ε)]
    rintro _ hy ⟨⟨y, ε⟩, hC, rfl⟩
    have e : ε * τ.sign x y * τ.sign x y = ε := by rw [mul_assoc, Int.units_mul_self, mul_one]
    exact hy (ε * τ.sign x y) ((congrArg (mk y · ∈ C) e).mpr hC)
  · refine ((finite_range (mk x)).subset ?_).isCompact
    rintro ⟨_, ε⟩ rfl
    exact ⟨ε, rfl⟩

instance [T2Space X] : T2Space (Cover τ) := by
  refine t2Space_iff_disjoint_nhds.2 fun a b hab => ?_
  change Disjoint (𝓝 a) (𝓝 b)
  by_cases hp : a.point = b.point
  · rw [nhds_eq, nhds_eq]
    refine disjoint_of_disjoint_of_mem ?_ range_mem_map range_mem_map
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    obtain rfl : z = y := congrArg point hz
    refine hab (?_ : mk _ _ = mk _ _)
    have := congrArg sheet hz
    simp only [near, hp, mul_left_inj] at this
    rw [hp, this]
  · exact (continuous_point.tendsto a).disjoint (disjoint_nhds_nhds.2 hp)
      (continuous_point.tendsto b)

/-- Over a space whose fibres are connected locally the covering has this property too. -/
theorem isFibrewiseConnected {p : X → S} (hp : FurtherTheory.IsFibrewiseConnected p) :
    FurtherTheory.IsFibrewiseConnected fun a : Cover τ => p a.point := by
  intro a N hN
  rw [nhds_eq] at hN
  obtain ⟨W, hW, hWN, hc⟩ := hp a.point _ (inter_mem hN a.eventually_near_near)
  refine ⟨a.near '' W, a.nhds_eq ▸ image_mem_map hW, image_subset_iff.2 fun y hy => (hWN hy).1,
    hc.mono fun t ht => ?_⟩
  refine (congrArg IsConnected (image_inter_preimage a.near W _)).mp
    (ht.image _ fun y hy => ContinuousAt.continuousWithinAt ?_)
  rw [ContinuousAt, nhds_eq]
  exact tendsto_map.congr' (hWN hy.1).2

end Cover

end FurtherNotions.SignSystem
