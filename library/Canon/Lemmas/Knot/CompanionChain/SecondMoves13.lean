/-
Checked moves of the stretch between the first and the second slide, file 13.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates2

/-!
# Checked moves of the stretch between the first and the second slide, file 13

## Main results

* `Knot.CompanionChain.second_run13`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 13 of the stretch between the first and the second slide. -/
def secondSteps13 : List Step := [
  .insert 3 10 (vertex 54000000708 707 80000000021), .delete 3 1, .delete 3 10,
  .insert 3 1 (vertex 54000000708 707 (-70000000000)),
  .insert 3 9 (vertex 52723551000 (-4427800023) 175000000012),
  .insert 3 4 (vertex 53999999429 821 5000000000),
  .insert 3 13 (vertex 53999999429 821 80000000015), .delete 3 1, .delete 3 12,
  .insert 3 0 (vertex 53999999091 (-417) 79999999984), .delete 3 1, .delete 3 0, .delete 3 10,
  .insert 3 1 (vertex 53999999091 (-417) (-40000000000)),
  .insert 3 11 (vertex 54000000213 (-977) 79999999979), .delete 3 1, .delete 3 10,
  .insert 3 0 (vertex 54000001000 0 80000000007), .delete 3 1,
  .insert 3 4 (vertex 39450698923 (-19327800617) (-5217652868582746858)), .delete 3 11,
  .insert 3 0 (vertex 54000000299 (-954) (-79999999980)), .delete 3 11,
  .insert 3 1 (vertex 51447099058 (-8855600335) (-269999999986)),
  .insert 2 1 (vertex 51447100000 (-8855600000) (-270000000000)),
  .insert 3 2 (vertex 39450698923 (-19327800617) (-5217652868566902038)), .delete 3 12,
  .insert 3 9 (vertex 53999999352 762 (-60000000000)),
  .insert 3 3 (vertex 52723550299 (-4427800953) (-174999999960)),
  .insert 3 0 (vertex 53361775990 (-2213900144) (-127500000007)),
  .insert 3 14 (vertex 54000000761 (-649) (-79999999990)), .delete 3 1, .delete 3 13,
  .insert 3 0 (vertex 54000000558 830 (-80000000023)), .delete 3 1, .delete 3 0, .delete 3 11,
  .insert 3 1 (vertex 54000000030 1000 (-80000000023)), .delete 3 12,
  .insert 3 1 (vertex 53680887530 (-1106949002) (-103750000047)),
  .insert 3 11 (vertex 54000000212 (-977) 0),
  .insert 3 3 (vertex 53840442917 (-553474447) (-91875000015)),
  .insert 3 14 (vertex 53999999398 798 (-80000000015)), .delete 3 1, .delete 3 13,
  .insert 3 0 (vertex 53999999090 (-415) (-79999999984)), .delete 3 1, .delete 3 0, .delete 3 11,
  .insert 3 1 (vertex 53999999551 (-893) (-79999999976)), .delete 3 12,
  .insert 3 1 (vertex 53920221426 (-276738392) (-85937499952)),
  .insert 3 12 (vertex 54100000000 0 (-80000000000)), .delete 3 1,
  .insert 1 3 (vertex (-41404300000) (-62582000000) (-270000000000)),
  .insert 1 1 (vertex (-41404300000) (-62582000000) (-90000000000)),
  .insert 1 1 (vertex (-41404300000) (-62582000000) 90000000000),
  .insert 1 1 (vertex (-41404300000) (-62582000000) 270000000000),
  .insert 1 2 (vertex (-49507300000) (-37770400000) 270000000000),
  .insert 1 1 (vertex (-16337400000) (-12464200000) 90000000000),
  .insert 1 1 (vertex (-16337400000) (-12464200000) (-90000000000)),
  .insert 1 2 (vertex (-62282000000) (-46709400000) (-270000000000)),
  .insert 1 1 (vertex (-196875100000) (-147649700000) (-90000000000)),
  .insert 1 1 (vertex (-196875100000) (-147649700000) 90000000000),
  .insert 1 2 (vertex (-50347500000) (-40521600000) 270000000000),
  .insert 1 1 (vertex (-50347500000) (-40521600000) 90000000000),
  .insert 1 1 (vertex (-50347500000) (-40521600000) (-90000000000)),
  .insert 1 1 (vertex (-50347500000) (-40521600000) (-270000000000)),
  .insert 1 2 (vertex 18415900000 (-1418300000) (-270000000000)),
  .insert 1 1 (vertex 18415900000 (-1418300000) (-90000000000)),
  .insert 1 1 (vertex 18415900000 (-1418300000) 90000000000),
  .insert 1 1 (vertex 18415900000 (-1418300000) 270000000000),
  .insert 1 2 (vertex 54591800000 41159600000 270000000000),
  .insert 1 1 (vertex 18015300000 13582700000 90000000000),
  .insert 1 1 (vertex 18015300000 13582700000 (-90000000000)),
  .insert 1 2 (vertex 74786600000 50077400000 (-270000000000)),
  .insert 1 1 (vertex 204613400000 137010000000 (-90000000000)),
  .insert 1 1 (vertex 204613400000 137010000000 90000000000),
  .insert 1 4 (vertex 140797500000 24815200000 270000000000),
  .insert 1 1 (vertex 242912200000 42812600000 90000000000),
  .insert 1 1 (vertex 242912200000 42812600000 (-90000000000)),
  .insert 1 2 (vertex 81266700000 17670700000 (-270000000000)),
  .insert 1 1 (vertex 81266700000 17670700000 (-90000000000)),
  .insert 1 1 (vertex 81266700000 17670700000 90000000000),
  .insert 1 1 (vertex 81266700000 17670700000 270000000000),
  .insert 1 2 (vertex 19110800000 8504200000 270000000000),
  .insert 1 1 (vertex 6306600000 2806400000 90000000000),
  .insert 1 1 (vertex 6306600000 2806400000 (-90000000000)),
  .insert 1 2 (vertex (-53223200000) (-46675900000) (-270000000000)),
  .insert 1 1 (vertex (-53223200000) (-46675900000) (-90000000000)),
  .insert 1 1 (vertex (-53223200000) (-46675900000) 90000000000),
  .insert 1 1 (vertex (-53223200000) (-46675900000) 270000000000),
  .insert 1 2 (vertex 34057800000 71571200000 270000000000),
  .insert 1 1 (vertex 105727800000 222183100000 90000000000),
  .insert 1 1 (vertex 105727800000 222183100000 (-90000000000)),
  .insert 1 4 (vertex (-135757900000) (-205196000000) (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-135757900000) (-205196000000) 90000000000), .delete 1 1,
  .insert 1 11 (vertex (-16614700000) (-13372100000) 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-16614700000) (-13372100000) (-90000000000)), .delete 1 1,
  .insert 1 3 (vertex 6077200000 (-468000000) (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex 6077200000 (-468000000) 90000000000), .delete 1 1,
  .insert 1 17 (vertex 26818000000 5831300000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex 26818000000 5831300000 90000000000), .delete 1 1,
  .insert 1 7 (vertex (-17563700000) (-15403000000) (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-17563700000) (-15403000000) 90000000000), .delete 1 1,
  .insert 3 7 (vertex 176373499153 171522199468 (-90000000000)), .delete 3 13,
  .insert 3 12 (vertex 39450699365 (-19327800946) (-5217652834946004491)), .delete 3 13,
  .delete 3 1, .delete 2 2, .insert 3 0 (vertex 39450699916 (-19327800680) (-5217652821785660397)),
  .delete 3 12, .insert 3 7 (vertex 54000001000 0 80000000000), .delete 3 12,
  .insert 3 11 (vertex 54733600898 (-5986599495) 1429437568416053861), .delete 3 12, .delete 3 1,
  .delete 2 4, .insert 3 4 (vertex 53361775985 (-2213899829) (-127500000021)),
  .insert 3 11 (vertex 53840442781 (-553474751) (-91874999999)),
  .insert 3 12 (vertex 53973128142 (-93217475) (-81999999981)),
  .insert 3 13 (vertex 54100000000 0 80000000000), .delete 3 14,
  .insert 3 0 (vertex 54733600898 (-5986599495) 1429437568418393147), .delete 3 14,
  .insert 3 1 (vertex 54000001001 (-8) 82000000000), .delete 1 7, .delete 1 4, .delete 1 3,
  .delete 1 8, .delete 1 8, .delete 1 5, .delete 1 3, .delete 1 4, .delete 1 3, .delete 1 4,
  .insert 3 10 (vertex 51446900000 (-8855700000) (-270000000000)), .delete 3 15,
  .insert 3 2 (vertex 39450600000 (-19328000000) (-5217661375477900000)), .delete 3 15,
  .insert 3 2 (vertex 176373300000 171522100000 (-90000000000)), .delete 3 15,
  .insert 3 2 (vertex 176373300000 171522100000 90000000000), .delete 3 15,
  .insert 3 2 (vertex 51928200000 50728300000 20661947579900000), .delete 3 15,
  .insert 3 2 (vertex 54733800000 (-5986500000) 1429433384770200000), .delete 3 15,
  .insert 3 2 (vertex 54000200000 0 82000000000), .delete 3 15,
  .insert 3 4 (vertex 53973300000 (-93300000) (-82000000000)), .delete 3 15,
  .insert 3 2 (vertex 53920100000 (-276900000) (-85937500000)), .delete 3 15,
  .insert 3 2 (vertex 53840200000 (-553400000) (-91875000000)), .delete 3 15,
  .insert 3 2 (vertex 53680900000 (-1106800000) (-103750000000)), .delete 3 15,
  .insert 3 2 (vertex 53362000000 (-2213900000) (-127500000000)), .delete 3 15,
  .insert 3 2 (vertex 52723600000 (-4428000000) (-175000000000)), .delete 3 15]

/-- The moves of part 13 are checked. -/
theorem second_run13 :
    run secondSteps13 second12 =
      some (scaleState chainScale secondEnd) :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
