/-
Checked moves of the stretch between the second and the third slide, file 2.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates1

/-!
# Checked moves of the stretch between the second and the third slide, file 2

## Main results

* `Knot.CompanionChain.third_run2`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 2 of the stretch between the second and the third slide. -/
def thirdSteps2 : List Step := [
  .insert 3 1 (vertex (-38200000767) (-38200000762) (-5000000025)), .delete 3 1, .delete 3 0,
  .delete 3 17, .insert 3 1 (vertex (-38200000715) (-38200000627) (-5000000476)), .delete 3 18,
  .insert 3 0 (vertex (-46100000852) (-19100000296) (-2500000433)),
  .insert 3 1 (vertex (-38199999782) (-38199999614) (-5000000911)), .delete 3 1,
  .insert 3 15 (vertex (-50049999438) 9549999668 1250000758),
  .insert 3 0 (vertex (-46099999620) 19099999727 2500000884),
  .insert 3 3 (vertex (-53999999166) (-83) 630), .delete 3 21, .delete 3 1, .delete 3 18,
  .insert 3 0 (vertex (-54000000515) (-114) 872), .delete 3 1, .delete 3 0, .delete 3 16,
  .insert 3 16 (vertex (-38200000092) 38199999908 5000000992), .delete 3 1,
  .insert 3 15 (vertex 129 54000000120 9999999015), .delete 3 1,
  .insert 3 15 (vertex 38199999908 38200000092 15000000992), .delete 3 1,
  .insert 3 15 (vertex 54000000165 986 20000000752), .delete 3 1,
  .insert 3 15 (vertex 54000000141 (-990) 80000000000), .delete 3 1,
  .insert 3 11 (vertex 51447099058 (-8855600335) (-269999999989)), .delete 3 17,
  .insert 3 16 (vertex 53999999628 (-964) (-20000000882)), .delete 3 17, .delete 3 1, .delete 2 14,
  .delete 1 0, .delete 1 0, .delete 1 43, .delete 1 1, .delete 1 1, .delete 1 1, .delete 1 0,
  .delete 1 2, .delete 1 1, .delete 1 1, .delete 1 0, .delete 1 0, .delete 1 2, .delete 1 1,
  .delete 1 0, .delete 1 3, .delete 1 0, .delete 1 1, .delete 1 1, .delete 1 2, .delete 1 0,
  .delete 1 1, .delete 1 2, .delete 1 0,
  .insert 1 5 (vertex (-57647400000) (-44130300000) 257504804200000), .delete 1 1,
  .insert 1 15 (vertex 4383000000 37434700000 87925200000), .delete 1 1,
  .insert 3 1 (vertex 51447099058 (-8855600336) (-270000000044)), .delete 3 16,
  .insert 3 15 (vertex 38199999040 (-38199999927) (-15000000803)), .delete 3 16, .delete 3 1,
  .delete 2 15, .insert 1 1 (vertex 6439400000 29993200000 (-9474270800000)), .delete 1 1,
  .insert 1 17 (vertex (-5218500000) (-7399300000) (-129694472400000)), .delete 1 1,
  .insert 1 9 (vertex (-25040900000) (-20133900000) 676841500000), .delete 1 1, .delete 1 20,
  .insert 3 12 (vertex (-54000000522) (-34) 895), .delete 3 15,
  .insert 3 14 (vertex 128 54000000120 9999999014), .delete 3 15, .delete 2 10, .delete 3 1,
  .insert 1 0 (vertex (-16171400000) (-19025600000) (-41211633900000)), .delete 1 1,
  .insert 3 4 (vertex 38199999044 (-38199999904) (-15000000879)), .delete 3 14,
  .insert 3 13 (vertex (-38199999854) (-38199999533) (-5000000911)), .delete 3 14, .delete 3 1,
  .delete 2 2, .insert 1 0 (vertex 103200000 (-2254100000) 19385369723500000), .delete 1 1,
  .insert 3 2 (vertex 51447099056 (-8855600330) (-270000000173)), .delete 3 13,
  .insert 3 12 (vertex (-38200000363) (-38199999143) (-5000000895)), .delete 3 13, .delete 3 1,
  .delete 2 0, .insert 1 15 (vertex (-26346900000) (-33446700000) (-2796722300000)),
  .insert 1 1 (vertex (-38353200000) (-38123600000) (-3005659800000)),
  .insert 3 0 (vertex (-38200000401) (-38199999084) (-5000000886)), .delete 3 12, .delete 3 1,
  .delete 2 0, .insert 3 1 (vertex 39450699916 (-19327800680) (-5217652821786868541)),
  .delete 3 11, .delete 1 21, .insert 3 5 (vertex 54733600898 (-5986599495) 1429437568421146940),
  .delete 3 11, .delete 3 1, .delete 2 5,
  .insert 3 0 (vertex 54733600898 (-5986599495) 1429437568424388470), .delete 3 10,
  .insert 1 17 (vertex 62504800000 40546100000 2350961298000000),
  .insert 1 1 (vertex 54912100000 (-6186800000) 1437328957542400000),
  .insert 1 19 (vertex 52171700000 46177900000 134059574339500000),
  .insert 1 1 (vertex 52168500000 46175800000 134063246326300000),
  .insert 1 1 (vertex 52162200000 46171600000 134070590299900000),
  .insert 1 1 (vertex 52159000000 46169500000 134074262286700000),
  .insert 1 26 (vertex 54805700000 (-4502000000) 1395860963100300000), .delete 1 1,
  .insert 1 0 (vertex 54892300000 (-6243500000) 1439162350972100000), .delete 1 1,
  .insert 1 21 (vertex 52008000000 49140000000 60197153666400000),
  .insert 1 1 (vertex 54776100000 (-5822600000) 1426532018795800000),
  .insert 1 1 (vertex 54838200000 (-7051100000) 1457039880544400000),
  .insert 1 1 (vertex 50885500000 38061100000 272240050770500000),
  .insert 3 1 (vertex 54733600557 (-5986599118) 1429437575873795882), .delete 3 10, .delete 2 8,
  .delete 3 9, .insert 3 1 (vertex 54733600557 (-5986599118) 1429437575873750448), .delete 3 9,
  .delete 1 28, .delete 1 30, .delete 1 4, .delete 1 2, .delete 1 7, .delete 1 20,
  .insert 1 24 (vertex 35564100000 25291000000 16712600000),
  .insert 1 1 (vertex 34325700000 19226300000 16778800000),
  .insert 1 1 (vertex 34325700000 19226300000 16017400000),
  .insert 3 4 (vertex 181 54000000131 9999999021), .delete 3 9,
  .insert 3 8 (vertex 54000000106 994 20000000551), .delete 3 9, .delete 2 2, .delete 3 1,
  .delete 1 27, .delete 1 0, .insert 1 1 (vertex 74287700000 50449100000 (-21637200000)),
  .delete 1 1, .delete 1 0, .insert 1 4 (vertex 47441800000 26629400000 124342644763700000),
  .insert 1 1 (vertex 73331300000 31495200000 (-2622833664800000)),
  .insert 1 4 (vertex 54880200000 (-5747700000) 1425978386030900000),
  .insert 1 1 (vertex 126049000000 101135500000 (-28806970388000000)),
  .insert 1 1 (vertex 126050200000 101118600000 (-28370409945300000)),
  .insert 1 21 (vertex 54869600000 (-5787900000) 1427833463632100000),
  .insert 1 1 (vertex 54869600000 (-5788000000) 1427835728503700000),
  .insert 1 1 (vertex 54869700000 (-5788100000) 1427840258246700000),
  .insert 1 1 (vertex 54869700000 (-5788200000) 1427842523118200000),
  .insert 1 33 (vertex 178744500000 174985900000 (-28590924895600000)), .delete 1 1,
  .insert 1 0 (vertex 178744500000 174985700000 (-28586395152600000)), .delete 1 1,
  .insert 1 28 (vertex 54747200000 (-6012200000) 1429753767886400000),
  .insert 1 1 (vertex 72101900000 25488100000 (-28020260346500000)),
  .insert 3 0 (vertex 53999999843 1480 20000000205), .delete 3 8,
  .insert 3 7 (vertex 176373499175 171522199435 89999998698), .delete 3 8, .delete 3 1,
  .delete 2 6, .delete 1 34, .delete 1 0, .delete 1 5, .delete 1 0, .delete 1 32, .delete 1 0,
  .delete 1 2, .delete 1 7, .delete 1 0,
  .insert 1 25 (vertex 73386300000 25445100000 (-14489433259200000)), .delete 1 1,
  .insert 1 26 (vertex 70943900000 30031300000 10197191868300000), .delete 1 1,
  .insert 1 17 (vertex 44908700000 36980200000 172646443847800000), .delete 1 1,
  .insert 1 20 (vertex (-23481700000) (-27806200000) (-2741236600000)), .delete 1 1,
  .insert 1 26 (vertex 20014900000 65906200000 21967500000),
  .insert 1 1 (vertex 19406700000 68360100000 20592500000),
  .insert 1 1 (vertex 29611300000 85714300000 (-21038000000)),
  .insert 1 23 (vertex 67367600000 45181400000 36728200000),
  .insert 1 1 (vertex 67367600000 45181400000 34317100000),
  .insert 1 1 (vertex 67367600000 45181400000 29495000000),
  .insert 1 1 (vertex 87417700000 75161100000 (-7528211885200000)),
  .insert 1 33 (vertex 87822700000 114318100000 52535800000), .delete 1 1,
  .insert 1 0 (vertex 86227100000 112649900000 (-177048700000)), .delete 1 1,
  .insert 1 21 (vertex 68267500000 25891500000 22315200000),
  .insert 1 1 (vertex 68267500000 25891500000 25712900000),
  .insert 1 1 (vertex 68267500000 25891500000 32508300000),
  .insert 1 1 (vertex 64875000000 26789400000 25273542993400000),
  .insert 1 37 (vertex 131379900000 140422800000 66326300000), .delete 1 1,
  .insert 1 0 (vertex 133559000000 144377300000 73983900000), .delete 1 1,
  .insert 1 9 (vertex 72197100000 28520200000 2568041800000),
  .insert 1 1 (vertex 155871800000 159661000000 84892000000),
  .insert 3 2 (vertex 210 54000000131 9999999025), .delete 3 7,
  .insert 3 6 (vertex 176373499161 171522199456 89999998554), .delete 3 7, .delete 3 1,
  .delete 2 0, .insert 3 1 (vertex (-27000000697) 27000000712 4999999920), .delete 1 27,
  .delete 1 7, .delete 1 0, .delete 1 2, .delete 1 5, .delete 1 0, .delete 1 3, .delete 1 4,
  .delete 1 0, .insert 1 28 (vertex 101887300000 82081400000 17333826732100000), .delete 1 1,
  .insert 1 18 (vertex 51459200000 27310600000 114364468591800000), .delete 1 1,
  .insert 1 7 (vertex 53044200000 34277700000 299123820500000), .delete 1 1, .delete 1 0,
  .insert 1 29 (vertex 69504600000 54041300000 (-2384470068600000)), .delete 1 1,
  .insert 1 14 (vertex (-40525700000) (-30734600000) (-214397312300000)),
  .insert 1 1 (vertex (-54005200000) 977800000 (-1214174521100000)),
  .insert 1 1 (vertex (-54583200000) 541200000 (-1219299185800000)),
  .insert 1 29 (vertex (-38254900000) (-38055400000) (-3003911900000)),
  .insert 1 1 (vertex (-54299400000) 762300000 (-822967594000000)),
  .insert 1 1 (vertex (-54303200000) 759600000 (-822967661300000)),
  .insert 3 4 (vertex 39450699870 (-19327800759) (-5217652823760551147)), .delete 3 7,
  .insert 3 6 (vertex (-54000000706) (-708) 878), .delete 3 7, .delete 3 1, .delete 2 2,
  .insert 3 1 (vertex 39450699870 (-19327800759) (-5217652823760457590)), .delete 3 6, .delete 1 4,
  .delete 1 0, .delete 1 29]

/-- The moves of part 2 are checked. -/
theorem third_run2 :
    run thirdSteps2 third1 =
      some third2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
