/-
A chart as a family of charts without parameters.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart

/-!
# Families of one chart

## Main definitions

* `FurtherTheory.LagrangianFloer.LZeroChart.toFamily`
-/

open scoped Manifold ContDiff

namespace FurtherTheory.LagrangianFloer

/-- A chart as a family without parameters. -/
def LZeroChart.toFamily {n : ℕ} {A : LagrangianPair n} (c : LZeroChart A) : LZeroChartFamily A 0 :=
  ⟨fun _ => c, c.toChart.open_target.preimage (by fun_prop),
    (contMDiffOn_symm_of_mem_maximalAtlas c.mem_maximalAtlas).comp
      (g := c.toChart.symm) (f := fun x : Coord 0 × Coord n × Coord n => x.2)
      contDiff_snd.contMDiff.contMDiffOn fun _ hx => hx,
    fun _ hz => (c.analyticOn_potential _ hz).comp analyticAt_snd⟩

end FurtherTheory.LagrangianFloer
