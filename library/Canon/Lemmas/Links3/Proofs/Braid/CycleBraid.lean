import Canon.Lemmas.Braid.GammaGroup.CycleBraid

/-!
# The cycle braid

The cycle braid `Braid.cycleBraid N` is the product of all Artin generators on `N` strands in
increasing order. It is the official torus braid `Braid.torusBraid` with one twist, and its `N`-th
power is the full twist.
-/

namespace Published3.Links

/-- **The cycle braid** on `N` strands is the official torus braid with one twist. -/
theorem cycleBraid_agreement (N : ℕ) : Braid.cycleBraid N = Braid.torusBraid N 1 :=
  Braid.cycleBraid_eq_torusBraid N

/-- The `N`-th power of the cycle braid on `N` strands is the full twist, the square of the Garside
element. -/
theorem cycleBraid_pow (N : ℕ) : Braid.cycleBraid N ^ N = Braid.garside N ^ 2 := by
  rw [← Braid.torusBraid_self, cycleBraid_agreement, Braid.torusBraid, Braid.torusBraid, zpow_one,
    zpow_natCast]

end Published3.Links
